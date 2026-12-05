import SSMComposition.CoinModel

set_option autoImplicit false

/-!
# The machine with blind tables

Layers are counted from `0` in this file. Every register is either kept or overwritten by the
current token plus one. Layer `q` has two pointer registers and two blind tables of `r` entries, one
for each parity of the block; in block `i` it records `f_i` at the positions `ω_i + q r + u` modulo
`N`, `u < r`. The output of a layer carries the states of all lower layers.

* The first pointer register of layer `q` is overwritten in block `q - 1` by `f_{q-1}(x_{q-1})`.
* The second one is overwritten in block `q` by `f_q(x_q)`, if the layer below knows `x_q` then.
* After block `q`, layer `q` knows `x_{q+1}` if its second register is nonempty or `x_q` lies in the
  blind windows `ω_q + [0, (q + 1) r)` of the layers `0, …, q`.
-/

namespace SSMComposition

namespace Coin

open Pipeline

/-- The registers: two pointers, and `r` entries of a table for each parity. -/
abbrev Reg (r : ℕ) : Type := Fin 2 ⊕ Fin 2 × Fin r

/-- The layer alphabet: the token, the pointer known ahead (coded, `0` for nothing), and the
registers of the lower layers. -/
abbrev Letter (N L r : ℕ) : Type := Fin N × Fin (N + 1) × (Fin L → Reg r → Fin (N + 1))

variable {N L r : ℕ}

/-- The shift of block `i`. -/
def shift (ω : Fin L → Fin N) (i : ℕ) : ℕ := if h : i < L then ω ⟨i, h⟩ else 0

/-- The distance of `x` from the shift of block `i`, modulo `N`. -/
def offset (ω : Fin L → Fin N) (i x : ℕ) : ℕ := (x + N - shift ω i) % N

/-- The recorded entry of table `q` at `x` in the tables of the layers up to `q`. -/
def look (ω : Fin L → Fin N) (q : ℕ) (P : ℕ → Reg r → ℕ) (x : ℕ) : ℕ :=
  if h : offset ω q x < (q + 1) * r then
    P (offset ω q x / r) (Sum.inr (Fin.ofNat 2 q, ⟨offset ω q x % r,
      Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h)⟩))
  else 0

/-- The pointer `x_{q+1}` as known by layer `q` after block `q` (coded, `0` for nothing). -/
def ahead (ω : Fin L → Fin N) (q : ℕ) (P : ℕ → Reg r → ℕ) : ℕ :=
  if P q (Sum.inl 1) ≠ 0 then P q (Sum.inl 1) else look ω q P (P q (Sum.inl 0) - 1)

/-- The register `ρ` of layer `q` is overwritten at time `t`; `P` are the registers of the lower
layers. -/
def Sel (ω : Fin L → Fin N) (q t : ℕ) (P : ℕ → Reg r → ℕ) : Reg r → Prop
  | Sum.inl 0 => (q = 0 ∧ t = 1) ∨
      (1 ≤ q ∧ 2 ≤ t ∧ (t - 2) / N + 1 = q ∧ P (q - 1) (Sum.inl 0) = (t - 2) % N + 1)
  | Sum.inl 1 => 1 ≤ q ∧ 2 ≤ t ∧ (t - 2) / N = q ∧ ahead ω (q - 1) P = (t - 2) % N + 1
  | Sum.inr (c, u) => 2 ≤ t ∧ Fin.ofNat 2 ((t - 2) / N) = c ∧
      (shift ω ((t - 2) / N) + q * r + u) % N = (t - 2) % N

/-- A register of a lower layer. -/
def peek (s : Fin L → Reg r → Fin (N + 1)) (l : ℕ) (ρ : Reg r) : ℕ :=
  if h : l < L then s ⟨l, h⟩ ρ else 0

open Classical in
/-- Keep or erase. -/
noncomputable def erase (P : Reg r → Prop) : (Reg r → ℝ) →ₗ[ℝ] (Reg r → ℝ) where
  toFun v ρ := if P ρ then 0 else v ρ
  map_add' v w := by
    funext ρ
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' a v := by
    funext ρ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- The snapshot after layer `ℓ`. -/
noncomputable def snap (ℓ : ℕ) (h : Reg r → ℝ) (s : Fin L → Reg r → Fin (N + 1)) (l : Fin L)
    (ρ : Reg r) : Fin (N + 1) :=
  if (l : ℕ) + 1 = ℓ then Fin.ofNat _ ⌊h ρ⌋₊ else s l ρ

open Classical in
/-- The machine. -/
noncomputable def machine [NeZero N] (ω : Fin L → Fin N) : Machine (Reg r) (Letter N L r) where
  emb a _ := (Fin.ofNat _ a, 0, 0)
  A ℓ t w := erase (Sel ω (ℓ - 1) t (peek w.2.2))
  b ℓ t w ρ := if Sel ω (ℓ - 1) t (peek w.2.2) ρ then (((w.1 : ℕ) + 1 : ℕ) : ℝ) else 0
  out ℓ _ h w := (w.1, Fin.ofNat _ (ahead ω (ℓ - 1) (peek (snap ℓ h w.2.2))), snap ℓ h w.2.2)

section Precision

variable [NeZero N] (ω : Fin L → Fin N) (x : ℕ → ℕ)

theorem lin_mem (ℓ s : ℕ) (ρ ρ' : Reg r) (k : ℕ) :
    (machine ω).lin x ℓ s (Pi.single ρ 1) k ρ' = 0 ∨
      (machine ω).lin x ℓ s (Pi.single ρ 1) k ρ' = 1 := by
  induction k with
  | zero =>
    by_cases h : ρ' = ρ
    · subst h; simp [Machine.lin]
    · simp [Machine.lin, h]
  | succ k ih =>
    simp only [Machine.lin, machine, erase, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact Or.inl rfl
    · exact ih

theorem aff_mem (ℓ s : ℕ) (ρ : Reg r) (k : ℕ) :
    ∃ n ≤ N, (machine ω).aff x ℓ s k ρ = (n : ℝ) := by
  induction k with
  | zero => exact ⟨0, by omega, by simp [Machine.aff]⟩
  | succ k ih =>
    simp only [Machine.aff, machine, erase, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
    split_ifs
    · exact ⟨_, Fin.is_lt _, zero_add _⟩
    · obtain ⟨n, hn, h⟩ := ih
      exact ⟨n, hn, by rw [add_zero]; exact h⟩

end Precision

section Run

variable [NeZero N] (ω : Fin L → Fin N) (x : ℕ → ℕ)

/-- The registers of layer `q` at time `t`. -/
noncomputable def st (q t : ℕ) (ρ : Reg r) : ℕ :=
  ⌊(machine ω).scan (q + 1) ((machine ω).y x q) t ρ⌋₊

/-- The registers of the lower layers, as seen by layer `q`. -/
noncomputable def below (q t : ℕ) : ℕ → Reg r → ℕ := peek ((machine ω).y x q t).2.2

theorem scan_eq (q t : ℕ) (ρ : Reg r) :
    (machine ω).scan (q + 1) ((machine ω).y x q) t ρ = (st ω x q t ρ : ℝ) := by
  obtain ⟨n, -, h⟩ := aff_mem ω x (q + 1) 0 ρ t
  have h2 := congrFun ((machine ω).scan_eq_aff x (q + 1) t) ρ
  rw [Nat.add_sub_cancel] at h2
  rw [st, h2, h, Nat.floor_natCast]

theorem st_le (q t : ℕ) (ρ : Reg r) : st ω x q t ρ ≤ N := by
  obtain ⟨n, hn, h⟩ := aff_mem ω x (q + 1) 0 ρ t
  have h2 := congrFun ((machine ω).scan_eq_aff x (q + 1) t) ρ
  rw [Nat.add_sub_cancel] at h2
  rw [st, h2, h, Nat.floor_natCast]
  exact hn

theorem st_zero (q : ℕ) (ρ : Reg r) : st ω x q 0 ρ = 0 := by
  simp [st, Machine.scan]

theorem y_fst (ℓ t : ℕ) : (((machine (r := r) ω).y x ℓ t).1 : ℕ) = x t % N := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => exact ih

open Classical in
theorem st_succ (q t : ℕ) (ρ : Reg r) :
    st ω x q (t + 1) ρ =
      if Sel ω q (t + 1) (below ω x q (t + 1)) ρ then x (t + 1) % N + 1 else st ω x q t ρ := by
  have h : (st ω x q (t + 1) ρ : ℝ) = if Sel ω q (t + 1) (below ω x q (t + 1)) ρ then
      ((x (t + 1) % N + 1 : ℕ) : ℝ) else (st ω x q t ρ : ℝ) := by
    rw [← scan_eq, ← scan_eq, ← y_fst (r := r) ω x q (t + 1)]
    rw [Machine.scan, Pi.add_apply]
    change (if Sel ω q (t + 1) (below ω x q (t + 1)) ρ then (0 : ℝ) else
      (machine ω).scan (q + 1) ((machine ω).y x q) t ρ) +
      (if Sel ω q (t + 1) (below ω x q (t + 1)) ρ then
        ((((machine (r := r) ω).y x q (t + 1)).1 + 1 : ℕ) : ℝ) else 0) = _
    split_ifs
    · exact zero_add _
    · exact add_zero _
  split_ifs at h ⊢ <;> exact_mod_cast h

theorem below_eq {q : ℕ} (hq : q ≤ L) (t l : ℕ) (hl : l < q) :
    below ω x q t l = st (r := r) ω x l t := by
  funext ρ
  induction q with
  | zero => omega
  | succ q ih =>
    have h1 : below ω x (q + 1) t l ρ = if l = q then st ω x q t ρ else below ω x q t l ρ := by
      rw [below, below, peek, peek, dif_pos (by omega), dif_pos (by omega)]
      change ((snap (q + 1) _ _ _ _ : Fin (N + 1)) : ℕ) = _
      simp only [snap]
      by_cases h : l = q
      · subst h
        rw [if_pos rfl, if_pos rfl]
        exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (st_le ω x l t ρ))
      · rw [if_neg (by omega), if_neg h]
    rw [h1]
    split_ifs with h
    · rw [h]
    · exact ih (by omega) (by omega)

theorem y_snd {q : ℕ} (t : ℕ) : (((machine (r := r) ω).y x (q + 1) t).2.1 : ℕ) =
    ahead ω q (below (r := r) ω x (q + 1) t) % (N + 1) := rfl

theorem st_none {q t : ℕ} {ρ : Reg r}
    (h : ∀ t', 1 ≤ t' → t' ≤ t → ¬ Sel ω q t' (below ω x q t') ρ) :
    st ω x q t ρ = 0 := by
  induction t with
  | zero => exact st_zero ω x q ρ
  | succ t ih =>
    rw [st_succ, if_neg (h _ (by omega) le_rfl)]
    exact ih fun t' h1 h2 => h t' h1 (by omega)

theorem st_load {q τ t : ℕ} {ρ : Reg r} (h1 : 1 ≤ τ) (h2 : τ ≤ t)
    (hs : Sel ω q τ (below ω x q τ) ρ)
    (h : ∀ t', τ < t' → t' ≤ t → ¬ Sel ω q t' (below ω x q t') ρ) :
    st ω x q t ρ = x τ % N + 1 := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [st_succ]
    by_cases ht : τ = t + 1
    · subst ht
      rw [if_pos hs]
    · rw [if_neg (h _ (by omega) le_rfl)]
      exact ih (by omega) fun t' h3 h4 => h t' h3 (by omega)

end Run

section Time

variable {t i j k : ℕ}

theorem exists_block (hN : 1 ≤ N) (ht : 2 ≤ t) :
    ∃ i j, j < N ∧ t = 2 + i * N + j ∧ (t - 2) / N = i ∧ (t - 2) % N = j := by
  refine ⟨_, _, Nat.mod_lt _ hN, ?_, rfl, rfl⟩
  have := Nat.div_add_mod (t - 2) N
  rw [mul_comm] at this
  omega

theorem block_eq (hj : j < N) : (2 + i * N + j - 2) / N = i ∧ (2 + i * N + j - 2) % N = j := by
  have h : 2 + i * N + j - 2 = j + i * N := by omega
  rw [h, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hj,
    Nat.mod_eq_of_lt hj]
  exact ⟨Nat.zero_add _, rfl⟩

theorem block_lt (h : 2 + i * N + j ≤ 1 + k * N) : i < k :=
  Nat.lt_of_mul_lt_mul_right (a := N) (by omega)

theorem le_block (hj : j < N) (h : 1 + k * N < 2 + i * N + j) : k ≤ i := by
  have : k * N < (i + 1) * N := by rw [add_mul, one_mul]; omega
  have := Nat.lt_of_mul_lt_mul_right this
  omega

end Time

end Coin

end SSMComposition
