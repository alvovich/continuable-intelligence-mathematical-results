import SSMComposition.Lower
import SSMComposition.Pipeline

set_option autoImplicit false

/-!
# Data of the two tasks, and the diagonal construction

The last layer of the diagonal pipeline holds the indicator of the pointer `x_{L-1}` and multiplies
its coordinate `j` by the entry `f_{L-1}(j)`.
-/

namespace SSMComposition

open Pipeline

/-- Natural numbers below `n`, as reals. -/
noncomputable def natSet (n : ℕ) : Finset ℝ := (Finset.range n).image fun i : ℕ => (i : ℝ)

theorem natCast_mem_natSet {n i : ℕ} (h : i < n) : (i : ℝ) ∈ natSet n :=
  Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr h, rfl⟩

theorem zero_mem_natSet {n : ℕ} (h : 0 < n) : (0 : ℝ) ∈ natSet n := by
  simpa using natCast_mem_natSet h

theorem one_mem_natSet {n : ℕ} (h : 1 < n) : (1 : ℝ) ∈ natSet n := by
  simpa using natCast_mem_natSet h

theorem card_natSet_le (N : ℕ) : (natSet (max N 2)).card ≤ 2 ^ (Nat.log 2 N + 1) := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_range]
  refine max_le (Nat.lt_pow_succ_log_self (by omega) N).le ?_
  rw [pow_succ]
  have := Nat.one_le_pow (Nat.log 2 N) 2 (by omega)
  omega

theorem value_zero (xs : ℕ → ℕ) (q : ℕ) : value 0 xs q = xs q := by
  cases q <;> simp [value]

/-- The tables of a composition instance. -/
def compositionTable {N K : ℕ} (I : Fin N × (Fin K → Fin N → Fin N)) (i j : ℕ) : ℕ :=
  if hij : i < K ∧ j < N then I.2 ⟨i, hij.1⟩ ⟨j, hij.2⟩ else 0

/-- The pointers of a composition instance. -/
def compositionPointer {N K : ℕ} (I : Fin N × (Fin K → Fin N → Fin N)) (i : ℕ) : ℕ :=
  pointer I.1 I.2 i

theorem compositionTable_pointer {N K : ℕ}
    (I : Fin N × (Fin K → Fin N → Fin N)) {i : ℕ} (hi : i < K) :
    compositionTable I i (compositionPointer I i) = compositionPointer I (i + 1) := by
  have h : compositionPointer I (i + 1) = I.2 ⟨i, hi⟩ (pointer I.1 I.2 i) := by
    rw [compositionPointer, pointer, dif_pos hi]
  rw [h, compositionTable, dif_pos ⟨hi, Fin.is_lt _⟩]
  rfl

theorem compositionTable_lt {N K : ℕ} (hN : 1 ≤ N) (I : Fin N × (Fin K → Fin N → Fin N)) (i j : ℕ) :
    compositionTable I i j < N := by
  simp only [compositionTable]
  split_ifs
  · exact Fin.is_lt _
  · omega

theorem compositionPointer_lt {N K : ℕ} (I : Fin N × (Fin K → Fin N → Fin N)) (i : ℕ) :
    compositionPointer I i < N := Fin.is_lt _

theorem compositionData {N g L K : ℕ} (hN : 1 ≤ N) (h : g + L ≤ K + 1)
    (I : Fin N × (Fin K → Fin N → Fin N)) :
    Data N g L K (compositionTable I) (compositionPointer I) where
  pos := hN
  depth := h
  lt _ _ := Fin.is_lt _
  next i hi := compositionTable_pointer I (by omega)
  tok i j _ _ := by have := compositionTable_lt hN I i j; omega

namespace Diagonal

/-- Multiplication of the coordinate `j` by `c`. -/
def scale (N j : ℕ) (c : ℝ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun v r := if (r : ℕ) = j then c * v r else v r
  map_add' v w := by
    funext r
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' a v := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The transitions: the last layer multiplies in the last block. -/
noncomputable def transition (N L q t a : ℕ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
  if q + 1 = L ∧ 2 ≤ t ∧ (t - 2) / N = L - 1 then scale N ((t - 2) % N) a else LinearMap.id

/-- The indicator of the pointer. -/
def enc (N x : ℕ) (r : Fin N) : ℝ := if (r : ℕ) = x then 1 else 0

/-- The readouts. -/
noncomputable def readout (N L q : ℕ) (h : Fin N → ℝ) : ℕ :=
  if q + 1 = L then ⌊∑ r, h r⌋₊ else ⌊∑ r : Fin N, (r : ℝ) * h r⌋₊

theorem transition_apply {N L : ℕ} (a : ℕ) (tab : ℕ → ℕ → ℕ) (q t : ℕ) (v : Fin N → ℝ) (r : Fin N) :
    transition N L q t (tableStream N a tab t) v r =
      if q + 1 = L ∧ t = 2 + (L - 1) * N + r then tab (L - 1) r * v r else v r := by
  unfold transition
  by_cases h : q + 1 = L ∧ 2 ≤ t ∧ (t - 2) / N = L - 1
  · have h4 := Nat.div_add_mod (t - 2) N
    rw [h.2.2, mul_comm] at h4
    rw [if_pos h]
    simp only [scale, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hr : (r : ℕ) = (t - 2) % N
    · have ht : t = 2 + (L - 1) * N + r := by omega
      rw [if_pos hr, if_pos ⟨h.1, ht⟩, ht, tableStream_entry _ _ _ _ _ r.2]
    · rw [if_neg hr, if_neg fun h' => hr (by omega)]
  · rw [if_neg h, if_neg, LinearMap.id_apply]
    rintro ⟨h1, h2⟩
    refine h ⟨h1, by omega, ?_⟩
    have h3 : t - 2 = r + (L - 1) * N := by omega
    have hN : 0 < N := by have := r.2; omega
    rw [h3, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt r.2, Nat.zero_add]

theorem orbit_apply {N L : ℕ} (a : ℕ) (tab : ℕ → ℕ → ℕ) (q s : ℕ) (v : Fin N → ℝ) (r : Fin N)
    (k : ℕ) : orbit (fun t => transition N L q t (tableStream N a tab t)) s v k r =
      if q + 1 = L ∧ s < 2 + (L - 1) * N + r ∧ 2 + (L - 1) * N + r ≤ s + k then
        tab (L - 1) r * v r else v r := by
  induction k with
  | zero =>
    rw [if_neg (by omega)]
    rfl
  | succ k ih =>
    rw [orbit, transition_apply, ih]
    by_cases h1 : q + 1 = L ∧ s + k + 1 = 2 + (L - 1) * N + r
    · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]
    · rw [if_neg h1]
      by_cases h2 : q + 1 = L ∧ s < 2 + (L - 1) * N + r ∧ 2 + (L - 1) * N + r ≤ s + k
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]

theorem readout_enc {N L q x : ℕ} (hq : q + 1 ≠ L) (hx : x < N) : readout N L q (enc N x) = x := by
  rw [readout, if_neg hq]
  rw [Finset.sum_eq_single (⟨x, hx⟩ : Fin N)]
  · simp [enc]
  · intro r _ hr
    have : (r : ℕ) ≠ x := fun h => hr (Fin.ext h)
    simp [enc, this]
  · simp

end Diagonal

open Diagonal in
theorem diagonal_upper (L N : ℕ) (hL : 1 ≤ L) (hN : 1 ≤ N) :
    ∃ (m : ℕ) (S : SSM L N m), S.IsDiagonal ∧ Solves S (composition N L) ∧
      HasFullPrecision S (composition N L) (Nat.log 2 N + 1) := by
  classical
  have hmem : ∀ (I : (composition N L).Instance) (P : Prop) [Decidable P] (r : Fin N) (w : ℝ),
      w = 0 ∨ w = 1 → (if P then (compositionTable I (L - 1) r : ℝ) * w else w) ∈
        natSet (max N 2) := by
    intro I P _ r w hw
    have h0 : (0 : ℝ) ∈ natSet (max N 2) := zero_mem_natSet (by omega)
    have h1 : (1 : ℝ) ∈ natSet (max N 2) := one_mem_natSet (by omega)
    have h2 : (compositionTable I (L - 1) r : ℝ) ∈ natSet (max N 2) :=
      natCast_mem_natSet (lt_max_of_lt_left (compositionTable_lt hN I _ _))
    rcases hw with rfl | rfl <;> split_ifs <;> simpa
  have key := Pipeline.exists_ssm (g := 0) (K := L) (composition N L) rfl hL
    (Equiv.refl (Fin N)) (natSet (max N 2)) (card_natSet_le N) (zero_mem_natSet (by omega))
    (one_mem_natSet (by omega)) (fun _ => enc N) (transition N L) (readout N L) compositionTable
    compositionPointer (fun _ => rfl) (fun I => compositionData hN (by omega) I)
    (fun I q hq t _ _ => ?_) (fun I => ?_) (fun I => ?_) (fun I q s k r r' _ _ => ?_)
    (fun I q k r _ _ => ?_)
  · obtain ⟨m, S, hS, hp, hd⟩ := key
    refine ⟨m, S, hd fun q t a r r' hr => ?_, hS, hp⟩
    unfold transition
    split_ifs <;> simp [scale, hr.symm]
  · have : final N 0 (fun _ => enc N) (transition N L) (compositionTable I) (compositionPointer I)
        q t =
        enc N (compositionPointer I q) := by
      funext r
      rw [final, orbit_apply, if_neg (fun h => absurd h.1 (by omega)), value_zero]
    rw [this, readout_enc (by omega : q + 1 ≠ L) (compositionPointer_lt I q), Nat.zero_add]
  · have hx : compositionPointer I (L - 1) < N := Fin.is_lt _
    have hm := (compositionData (g := 0) (L := L) hN (by omega) I).moment_le (L - 1) (by omega)
    have hLN : 1 + L * N = 1 + (L - 1) * N + N := by
      obtain ⟨q, rfl⟩ : ∃ q, L = q + 1 := ⟨L - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      ring
    simp only [Nat.zero_add] at hm
    rw [readout, if_pos (by omega),
      Finset.sum_eq_single (⟨compositionPointer I (L - 1), hx⟩ : Fin N)]
    · rw [final, orbit_apply, if_pos ⟨by omega, by omega, by simp only; omega⟩,
        value_zero]
      · simp only [enc, if_true, mul_one, Nat.floor_natCast]
        rw [compositionTable_pointer I (by omega), show L - 1 + 1 = L by omega]
        rfl
    · intro r _ hr
      have hr' : (r : ℕ) ≠ compositionPointer I (L - 1) := fun h => hr (Fin.ext h)
      rw [final, orbit_apply, value_zero]
      simp [enc, hr']
    · simp
  · have : (composition N L).answer I < N := Fin.is_lt _
    omega
  · refine Set.mem_of_eq_of_mem (s := (natSet (max N 2) : Set ℝ)) (orbit_apply (L := L)
      (compositionPointer I 0) (compositionTable I) q s _ r' k) (hmem I _ r' _ ?_)
    by_cases h : r' = r
    · subst h; simp
    · simp [h]
  · refine Set.mem_of_eq_of_mem (s := (natSet (max N 2) : Set ℝ)) (orbit_apply (L := L)
      (compositionPointer I 0) (compositionTable I) q _ _ r k) (hmem I _ r _ ?_)
    unfold enc
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem main_diagonal : DiagonalStatement :=
  ⟨fun _ _ _ _ _ _ S hd hL hLK hS hp => diagonal_lower S hd hL hLK hS hp, diagonal_upper⟩

end SSMComposition
