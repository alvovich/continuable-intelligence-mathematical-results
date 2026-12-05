import TreeSlides.ValveKRoute

/-!
# Counting tokens inside and beyond the valves
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace TreeSlides

namespace ValveK

variable {K r : ℕ}

/-- the part with `i` valves of the side `s` and `j` valves of the other side -/
def rho (s : Bool) (j i : ℕ) : VV K r → ℕ
  | Sum.inl _ => if 1 ≤ i then 1 else 0
  | Sum.inr (s', a, l) =>
    if (if l.lv = 0 then a.1 else a.1 + 1) < (if s' = s then i else j) then 1 else 0

/-- valve `k` with its pendant path -/
def zeta (s : Bool) (k : ℕ) : VV K r → ℕ
  | Sum.inl _ => 0
  | Sum.inr (s', a, l) => if s' = s ∧ a.1 = k ∧ l.lv = 0 then 1 else 0

/-- the cell before valve `k` -/
def alpha (s : Bool) (k : ℕ) : VV K r → ℕ
  | Sum.inl _ => if k = 0 then 1 else 0
  | Sum.inr (s', a, l) => if s' = s ∧ a.1 + 1 = k ∧ ¬ l.lv = 0 then 1 else 0

/-- the part beyond the first `k` valves of the side `s` -/
def beta (s : Bool) (k : ℕ) : VV K r → ℕ
  | Sum.inl _ => 0
  | Sum.inr (s', a, l) => if s' = s ∧ k ≤ (if l.lv = 0 then a.1 else a.1 + 1) then 1 else 0

/-- the part of the side `s` from valve `k` on -/
def lev (s : Bool) (k : ℕ) : VV K r → ℕ
  | Sum.inl _ => 0
  | Sum.inr (s', a, _) => if s' = s ∧ k ≤ a.1 then 1 else 0

/-- total weight -/
def N (S : Finset (VV K r)) (w : VV K r → ℕ) : ℕ := ∑ v ∈ S, w v

theorem N_add (S : Finset (VV K r)) (w w' : VV K r → ℕ) : N S (fun v => w v + w' v) = N S w + N S w' :=
  Finset.sum_add_distrib

theorem N_mono (S : Finset (VV K r)) {w w' : VV K r → ℕ} (h : ∀ v, w v ≤ w' v) : N S w ≤ N S w' :=
  Finset.sum_le_sum fun v _ => h v

theorem rho_succ (s : Bool) (j i : ℕ) (v : VV K r) :
    rho s j (i + 1) v = rho s j i v + alpha s i v + zeta s i v := by
  rcases v with k | ⟨s', a, l⟩
  · simp only [rho, alpha, zeta]
    split_ifs <;> omega
  · simp only [rho, alpha, zeta]
    by_cases hs : s' = s <;> by_cases hl : l.lv = 0 <;> simp only [hs, hl, if_true, if_false,
      true_and, false_and, and_true, not_true, not_false_iff, and_false] <;> split_ifs <;> omega

theorem rho_zero_succ (s : Bool) (j : ℕ) (v : VV K r) :
    rho s (j + 1) 0 v = rho s j 0 v + zeta (!s) j v + (if j = 0 then 0 else alpha (!s) j v) := by
  rcases v with k | ⟨s', a, l⟩
  · simp only [rho, alpha, zeta]
    split_ifs <;> omega
  · simp only [rho, alpha, zeta]
    by_cases hs : s' = s
    · have : s' ≠ !s := by cases s <;> simp_all
      simp [hs]
    · have : s' = !s := by cases s <;> cases s' <;> simp_all
      subst this
      by_cases hl : l.lv = 0 <;> simp only [hs, hl, if_true, if_false, true_and, and_true,
        not_true, not_false_iff, and_false] <;> split_ifs <;> omega

theorem rho_swap (s : Bool) {j i : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (v : VV K r) :
    rho s j i v = rho (!s) i j v := by
  rcases v with k | ⟨s', a, l⟩
  · simp [rho, hi, hj]
  · simp only [rho]
    cases s <;> cases s' <;> simp

theorem rho_beta (s : Bool) {j i : ℕ} (hi : 1 ≤ i) (v : VV K r) :
    rho s j i v + beta s i v + beta (!s) j v = 1 := by
  rcases v with k | ⟨s', a, l⟩
  · simp [rho, beta, hi]
  · simp only [rho, beta]
    generalize (if l.lv = 0 then a.1 else a.1 + 1) = b
    by_cases hs : s' = s
    · have : s' ≠ !s := by cases s <;> simp_all
      simp only [hs, if_true, true_and]
      have h2 : s ≠ !s := by cases s <;> simp
      simp only [h2, false_and, if_false]
      split_ifs <;> omega
    · have : s' = !s := by cases s <;> cases s' <;> simp_all
      subst this
      simp only [hs, if_false, false_and, true_and]
      split_ifs <;> omega

theorem lev_zero (s : Bool) {j : ℕ} (v : VV K r) :
    lev s 0 v = rho (!s) j 0 v + beta s j v := by
  rcases v with k | ⟨s', a, l⟩
  · simp [rho, beta, lev]
  · simp only [rho, beta, lev]
    generalize (if l.lv = 0 then a.1 else a.1 + 1) = b
    by_cases hs : s' = s
    · have h2 : s ≠ !s := by cases s <;> simp
      simp only [hs, h2, true_and, if_false]
      split_ifs <;> omega
    · have : s' = !s := by cases s <;> cases s' <;> simp_all
      subst this
      simp

theorem lev_ge_succ (s : Bool) (k : ℕ) (v : VV K r) : lev s (k + 1) v + zeta s k v ≤ lev s k v := by
  rcases v with i | ⟨s', a, l⟩
  · simp [zeta, lev]
  · simp only [zeta, lev]
    by_cases hs : s' = s <;> simp only [hs, true_and, false_and, if_false] <;>
      (try split_ifs) <;> omega

theorem lev_ge_beta (s : Bool) (k : ℕ) (v : VV K r) : beta s (k + 1) v + zeta s k v ≤ lev s k v := by
  rcases v with i | ⟨s', a, l⟩
  · simp [zeta, lev, beta]
  · simp only [zeta, lev, beta]
    by_cases hs : s' = s <;> simp only [hs, true_and, false_and, if_false] <;>
      (try split_ifs) <;> omega

theorem beta_ge_succ (s : Bool) (k : ℕ) (v : VV K r) :
    beta s (k + 1) v + zeta s k v ≤ beta s k v := by
  rcases v with i | ⟨s', a, l⟩
  · simp [zeta, beta]
  · simp only [zeta, beta]
    by_cases hs : s' = s <;> simp only [hs, true_and, false_and, if_false] <;>
      (try split_ifs) <;> omega

/-- The edges between the inside and the outside. -/
theorem rho_edge {s : Bool} {j i : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {u v : VV K r} (h : E u v)
    (hne : rho s j i u ≠ rho s j i v) : ∃ s' a, u = n s' a .x ∧ v = n s' a .z ∧
      a.1 + 1 = (if s' = s then i else j) ∧ rho s j i u = 0 := by
  have hc : ∀ s' : Bool, 1 ≤ (if s' = s then i else j) := fun s' => by split <;> assumption
  cases h with
  | x s' a =>
    refine ⟨s', a, rfl, rfl, ?_⟩
    simp only [rho] at hne ⊢
    simp only [Lab.lv, one_ne_zero, if_true, if_false] at hne ⊢
    generalize (if s' = s then i else j) = b at *
    split_ifs at hne ⊢ <;> omega
  | z s' a =>
    exfalso
    apply hne
    rcases pred_cases s' a with ⟨h0, h⟩ | ⟨b, hb, h⟩ <;> rw [h]
    · have := hc s'
      rcases cend_cases (K := K) (r := r) s' with h | h <;> rw [h] <;> simp [rho, hi, h0, Lab.lv] <;> omega
    · simp [rho, hb, Lab.lv]
  | _ => simp [rho, Lab.lv] at hne

theorem rho_adj {s : Bool} {j i : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {u v : VV K r} (h : (G K r).Adj u v)
    (hlt : rho s j i v < rho s j i u) : ∃ s' a, u = n s' a .z ∧
      a.1 + 1 = (if s' = s then i else j) := by
  rcases h with h | h
  · obtain ⟨s', a, _, _, _, h0⟩ := rho_edge hi hj h hlt.ne'
    omega
  · obtain ⟨s', a, _, h1, h2, _⟩ := rho_edge hi hj h hlt.ne
    exact ⟨s', a, h1, h2⟩

theorem slide_N {S T : Finset (VV K r)} (h : Slide (G K r) (r + 4) S T) : ∃ u v, (G K r).Adj u v ∧ u ∈ S ∧
    v ∉ S ∧ u ∉ T ∧ v ∈ T ∧ (∀ x, x ≠ u → x ∈ S → x ∈ T) ∧ ∀ w, N T w + w u = N S w + w v := by
  obtain ⟨_, _, u, v, hadj, hu, hv, rfl⟩ := h
  refine ⟨u, v, hadj, hu, hv, by simp [hadj.ne], by simp, fun x hx hxS => by simp [hx, hxS], ?_⟩
  intro w
  unfold N
  rw [Finset.sum_insert (by simp [hv]), add_assoc, Finset.sum_erase_add _ _ hu, add_comm]

/-- the spine vertex of valve `k` is occupied -/
def occ (s : Bool) (k : ℕ) (S : Finset (VV K r)) : Prop := ∀ a : Fin K, a.1 = k → n s a .z ∈ S

theorem le_N {S : Finset (VV K r)} {w : VV K r → ℕ} {v : VV K r} (hv : v ∈ S) : w v ≤ N S w :=
  Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hv

theorem adj_q (s : Bool) (a : Fin K) {i j : Fin (r + 3)} (h : j.1 + 1 = i.1) :
    E (n s a (.q i)) (n s a (.q j)) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  simp only at h
  subst h
  exact E.q s a ⟨j, by omega⟩

theorem adj_h (s : Bool) (a : Fin K) {i j : Fin (r + 1)} (h : j.1 + 1 = i.1) :
    E (n s a (.h i)) (n s a (.h j)) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  simp only at h
  subst h
  exact E.h s a ⟨j, by omega⟩

theorem adj_c {i j : Fin (r + 3)} (h : j.1 + 1 = i.1) : E (c i : VV K r) (c j) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  simp only at h
  subst h
  exact E.cc ⟨j, by omega⟩

/-- F1 -/
theorem one_le_zeta {S : Finset (VV K r)} (hS : IsPVC (G K r) (r + 4) S) (s : Bool) {k : ℕ}
    (hk : k < K) : 1 ≤ N S (zeta s k) := by
  obtain ⟨i, _, hi⟩ := tok_of (k := r + 3) hS
    (fun i => if h : i < r + 3 then n s ⟨k, hk⟩ (.q ⟨r + 2 - i, by omega⟩) else n s ⟨k, hk⟩ .z)
    (by
      intro i hi
      simp only [hi, dif_pos]
      by_cases h : i + 1 < r + 3
      · simp only [h, dif_pos]
        exact Or.inl (adj_q _ _ (by simp only; omega))
      · simp only [h, dif_neg, not_false_iff]
        have e : (⟨r + 2 - i, by omega⟩ : Fin (r + 3)) = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        rw [e]
        exact Or.inl (E.q0 _ _))
    (by
      intro i j hij hj
      have h : i < r + 3 := by omega
      simp only [h, dif_pos]
      by_cases h' : j < r + 3
      · simp only [h', dif_pos, ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and, Lab.q.injEq,
          Fin.mk.injEq]
        omega
      · simp [h'])
  refine le_trans ?_ (le_N (w := zeta s k) hi)
  by_cases h : i < r + 3
  · simp [h, zeta, Lab.lv]
  · simp [h, zeta, Lab.lv]

/-- F2 -/
theorem one_le_alpha {S : Finset (VV K r)} (hS : IsPVC (G K r) (r + 4) S) {s : Bool} {a : Fin K}
    (ha : n s a .z ∉ S) : 1 ≤ N S (alpha s a.1) := by
  have hE := E.z (r := r) s a
  rcases pred_cases (r := r) s a with ⟨h0, hp⟩ | ⟨b, hb, hp⟩
  · have h : ∃ i, c i ∈ S := by
      rw [hp] at hE
      cases s
      · obtain ⟨i, _, hi⟩ := tok_of (k := r + 3) hS
          (fun i => if h : i < r + 3 then c ⟨r + 2 - i, by omega⟩ else n false a .z)
          (by
            intro i hi
            simp only [hi, dif_pos]
            by_cases h : i + 1 < r + 3
            · simp only [h, dif_pos]
              exact Or.inl (adj_c (by simp only; omega))
            · simp only [h, dif_neg, not_false_iff]
              have e : (⟨r + 2 - i, by omega⟩ : Fin (r + 3)) = 0 :=
                Fin.ext (by simp only [Fin.val_zero]; omega)
              rw [e]
              exact Or.inr hE)
          (by
            intro i j hij hj
            have h : i < r + 3 := by omega
            simp only [h, dif_pos]
            by_cases h' : j < r + 3
            · simp only [h', dif_pos, ne_eq, Sum.inl.injEq, Fin.mk.injEq]
              omega
            · simp [h'])
        by_cases h : i < r + 3
        · simp only [h, dif_pos] at hi; exact ⟨_, hi⟩
        · simp only [h, dif_neg, not_false_iff] at hi; exact absurd hi ha
      · obtain ⟨i, _, hi⟩ := tok_of (k := r + 3) hS
          (fun i => if h : i < r + 3 then c ⟨i, h⟩ else n true a .z)
          (by
            intro i hi
            simp only [hi, dif_pos]
            by_cases h : i + 1 < r + 3
            · simp only [h, dif_pos]
              exact Or.inr (adj_c (by simp only))
            · simp only [h, dif_neg, not_false_iff]
              have e : (⟨i, hi⟩ : Fin (r + 3)) = Fin.last _ :=
                Fin.ext (by simp only [Fin.val_last]; omega)
              rw [e]
              exact Or.inr hE)
          (by
            intro i j hij hj
            have h : i < r + 3 := by omega
            simp only [h, dif_pos]
            by_cases h' : j < r + 3
            · simp only [h', dif_pos, ne_eq, Sum.inl.injEq, Fin.mk.injEq]
              omega
            · simp [h'])
        by_cases h : i < r + 3
        · simp only [h, dif_pos] at hi; exact ⟨_, hi⟩
        · simp only [h, dif_neg, not_false_iff] at hi; exact absurd hi ha
    obtain ⟨i, hi⟩ := h
    exact le_trans (by simp [alpha, h0]) (le_N (w := alpha s a.1) hi)
  · rw [hp] at hE
    obtain ⟨i, _, hi⟩ := tok_of (k := r + 3) hS
      (fun i => if h : i < r + 1 then n s b (.h ⟨r - i, by omega⟩) else
        if i = r + 1 then n s b .x else if i = r + 2 then n s b .y else n s a .z)
      (by
        intro i hi
        by_cases h1 : i + 1 < r + 1
        · simp only [h1, (by omega : i < r + 1), dif_pos]
          exact Or.inl (adj_h _ _ (by simp only; omega))
        · by_cases h2 : i < r + 1
          · simp only [h2, dif_pos, (by omega : i + 1 = r + 1), lt_irrefl, dif_neg, not_false_iff,
              if_true]
            have e : (⟨r - i, by omega⟩ : Fin (r + 1)) = 0 :=
              Fin.ext (by simp only [Fin.val_zero]; omega)
            rw [e]
            exact Or.inl (E.h0 _ _)
          · rcases (by omega : i = r + 1 ∨ i = r + 2) with rfl | rfl
            · rw [dif_neg (show ¬ r + 1 < r + 1 by omega), if_pos rfl,
                dif_neg (show ¬ r + 1 + 1 < r + 1 by omega),
                if_neg (show ¬ r + 1 + 1 = r + 1 by omega), if_pos rfl]
              exact Or.inr (E.y _ _)
            · rw [dif_neg (show ¬ r + 2 < r + 1 by omega),
                if_neg (show ¬ r + 2 = r + 1 by omega), if_pos rfl,
                dif_neg (show ¬ r + 2 + 1 < r + 1 by omega),
                if_neg (show ¬ r + 2 + 1 = r + 1 by omega),
                if_neg (show ¬ r + 2 + 1 = r + 2 by omega)]
              exact Or.inr hE)
      (by
        intro i j hij hj
        by_cases h1 : j < r + 1
        · simp only [h1, (by omega : i < r + 1), dif_pos, ne_eq, Sum.inr.injEq, Prod.mk.injEq,
            true_and, Lab.h.injEq, Fin.mk.injEq]
          omega
        · simp only [h1, dif_neg, not_false_iff]
          split_ifs <;> first | omega | simp)
    have key : ∀ v : VV K r, v ∈ S → alpha s a.1 v = 1 → 1 ≤ N S (alpha s a.1) :=
      fun v hv h => h ▸ le_N (w := alpha s a.1) hv
    split_ifs at hi
    · exact key _ hi (by simp [alpha, hb, Lab.lv])
    · exact key _ hi (by simp [alpha, hb, Lab.lv])
    · exact key _ hi (by simp [alpha, hb, Lab.lv])
    · exact absurd hi ha

theorem N_rho_succ (S : Finset (VV K r)) (s : Bool) (j i : ℕ) :
    N S (rho s j (i + 1)) = N S (rho s j i) + N S (alpha s i) + N S (zeta s i) := by
  rw [← N_add, ← N_add]
  exact Finset.sum_congr rfl fun v _ => rho_succ s j i v

theorem N_rho_swap (S : Finset (VV K r)) (s : Bool) {j i : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    N S (rho s j i) = N S (rho (!s) i j) :=
  Finset.sum_congr rfl fun v _ => rho_swap s hi hj v

theorem base_le {S : Finset (VV K r)} (hS : IsPVC (G K r) (r + 4) S) (s : Bool) : ∀ {j : ℕ}, j ≤ K →
    j ≤ N S (rho s j 0) := by
  intro j
  induction j with
  | zero => intro _; exact Nat.zero_le _
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := one_le_zeta hS (!s) (k := j) (by omega)
    have h3 : N S (fun v => rho s j 0 v + zeta (!s) j v) ≤ N S (rho s (j + 1) 0) :=
      N_mono S fun v => by rw [rho_zero_succ]; exact Nat.le_add_right _ _
    rw [N_add] at h3
    omega

/-- the increments do not depend on the other side -/
theorem N_rho_wall (S : Finset (VV K r)) (s : Bool) (j j' p : ℕ) : ∀ i : ℕ, p ≤ i →
    N S (rho s j i) + N S (rho s j' p) = N S (rho s j' i) + N S (rho s j p) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => rw [add_comm]
  | succ i _ ih => rw [N_rho_succ, N_rho_succ]; omega

/-- a free spine vertex costs a toll -/
theorem toll_free {S : Finset (VV K r)} (hS : IsPVC (G K r) (r + 4) S) {s : Bool} (j : ℕ) {a : Fin K}
    (ha : n s a .z ∉ S) : N S (rho s j a.1) + 2 ≤ N S (rho s j (a.1 + 1)) := by
  have h1 := one_le_alpha hS ha
  have h2 := one_le_zeta hS s a.2
  rw [N_rho_succ]
  omega

/-- a trajectory -/
structure Tr (f : ℕ → Finset (VV K r)) (M : ℕ) : Prop where
  pvc : ∀ t ≤ M, IsPVC (G K r) (r + 4) (f t)
  step : ∀ t < M, Slide (G K r) (r + 4) (f t) (f (t + 1))

theorem toll {f : ℕ → Finset (VV K r)} {M : ℕ} (hf : Tr f M) {s : Bool} {j i τ : ℕ} (hτ : τ ≤ M)
    (hj : 1 ≤ j) (hjK : j ≤ K) (hwall : ∀ t ≤ τ, occ (!s) (j - 1) (f t))
    (h0 : ∀ i' ≤ i, j + 2 * i' ≤ N (f 0) (rho s j i')) :
    ∀ i' ≤ i, ∀ t ≤ τ, j + 2 * i' ≤ N (f t) (rho s j i') := by
  intro i'
  induction i' with
  | zero => intro _ t ht; exact base_le (hf.pvc t (by omega)) s hjK
  | succ i' ih =>
    intro hi' t
    induction t with
    | zero => intro _; exact h0 _ hi'
    | succ t iht =>
      intro ht
      have h1 := iht (by omega)
      obtain ⟨u, v, hadj, hu, hv, hu', hv', _, hN⟩ := slide_N (hf.step t (by omega))
      have h2 := hN (rho s j (i' + 1))
      by_cases hlt : rho s j (i' + 1) v < rho s j (i' + 1) u
      · obtain ⟨s', a, rfl, ha⟩ := rho_adj (by omega) hj hadj hlt
        by_cases hs : s' = s
        · subst hs
          rw [if_pos rfl] at ha
          have hai : a.1 = i' := by omega
          have h3 := toll_free (hf.pvc (t + 1) (by omega)) j hu'
          have h4 := ih (by omega) (t + 1) (by omega)
          rw [hai] at h3
          omega
        · rw [if_neg hs] at ha
          have : s' = !s := by cases s <;> cases s' <;> simp_all
          subst this
          exact absurd (hwall (t + 1) (by omega) a (by omega)) hu'
      · omega

/-- With both gates closed the number inside is constant. -/
theorem closed {f : ℕ → Finset (VV K r)} {M : ℕ} (hf : Tr f M) {s : Bool} {j i : ℕ} (hi : 1 ≤ i)
    (hj : 1 ≤ j) {t₀ : ℕ} : ∀ t, t₀ ≤ t → t ≤ M →
    (∀ r, t₀ ≤ r → r ≤ t → occ s (i - 1) (f r) ∧ occ (!s) (j - 1) (f r)) →
    N (f t) (rho s j i) = N (f t₀) (rho s j i) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => intro _ _; rfl
  | succ t ht ih =>
    intro hM h
    rw [← ih (by omega) fun r h1 h2 => h r h1 (by omega)]
    obtain ⟨u, v, hadj, hu, hv, hu', hv', _, hN⟩ := slide_N (hf.step t (by omega))
    have h2 := hN (rho s j i)
    have key : ∀ r, t₀ ≤ r → r ≤ t + 1 → ∀ (s' : Bool) (a : Fin K),
        a.1 + 1 = (if s' = s then i else j) → n s' a .z ∈ f r := by
      intro r hr1 hr2 s' a ha
      by_cases hs : s' = s
      · rw [if_pos hs] at ha; rw [hs]; exact (h r hr1 hr2).1 a (by omega)
      · rw [if_neg hs] at ha
        have : s' = !s := by cases s <;> cases s' <;> simp_all
        subst this
        exact (h r hr1 hr2).2 a (by omega)
    rcases lt_trichotomy (rho s j i v) (rho s j i u) with hlt | heq | hlt
    · obtain ⟨s', a, rfl, ha⟩ := rho_adj hi hj hadj hlt
      exact absurd (key (t + 1) (by omega) le_rfl s' a ha) hu'
    · omega
    · obtain ⟨s', a, rfl, ha⟩ := rho_adj hi hj hadj.symm hlt
      exact absurd (key t ht (by omega) s' a ha) hv

/-- The gate of the other side stays closed as long as the gate of this side. -/
theorem wall {f : ℕ → Finset (VV K r)} {M : ℕ} (hf : Tr f M) (hX : AllZ (f 0)) {s : Bool} {j i : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hiK : i ≤ K)
    (h1 : N (f 0) (rho s j i) < i + 2 * j)
    (h2 : ∀ j' ≤ j - 1, i + 2 * j' ≤ N (f 0) (rho (!s) i j')) :
    ∀ t ≤ M, (∀ r < t, occ s (i - 1) (f r)) → ∀ r ≤ t, occ (!s) (j - 1) (f r) := by
  intro t
  induction t with
  | zero =>
    intro _ _ r hr a _
    rw [Nat.le_zero.1 hr]; exact hX _ a
  | succ t ih =>
    intro ht hocc
    have hprev := ih (by omega) fun r hr => hocc r (by omega)
    intro r hr
    rcases Nat.lt_or_ge r (t + 1) with hrt | hrt
    · exact hprev r (by omega)
    obtain rfl : r = t + 1 := by omega
    intro a ha
    by_contra hno
    have hconst := closed hf hi hj (s := s) (t₀ := 0) t (Nat.zero_le _) (by omega)
      fun r _ hr => ⟨hocc r (by omega), hprev r hr⟩
    obtain ⟨u, v, hadj, hu, hv, hu', hv', hkeep, hN⟩ := slide_N (hf.step t (by omega))
    have hua : u = n (!s) a .z := by
      by_contra hne
      exact hno (hkeep _ (fun e => hne e.symm) (hprev t le_rfl a ha))
    have hocc' : ∀ r ≤ t + 1, occ (!(!s)) (i - 1) (f r) := by
      rw [Bool.not_not]
      intro r hr b hb
      rcases Nat.lt_or_ge r (t + 1) with hrt | hrt
      · exact hocc r hrt b hb
      obtain rfl : r = t + 1 := by omega
      refine hkeep _ ?_ (hocc t (by omega) b hb)
      rw [hua]
      simp
    have h3 := toll hf (s := !s) (j := i) (i := j - 1) (τ := t + 1) ht hi hiK hocc' h2 (j - 1)
      le_rfl (t + 1) le_rfl
    have h4 := toll_free (hf.pvc (t + 1) ht) i hno
    rw [ha, show j - 1 + 1 = j by omega] at h4
    rw [N_rho_swap _ _ hi hj] at h1 hconst
    rw [N_rho_swap _ _ hi hj] at hconst
    have h5 := hN (rho (!s) i j)
    have h6 : rho (!s) i j u = 1 := by
      rw [hua]; simp [rho, Lab.lv]; omega
    have h7 : rho (!s) i j v ≤ 1 := by
      rcases v with k | ⟨s', b, l⟩ <;> simp only [rho] <;> split_ifs <;> omega
    omega

end ValveK

end TreeSlides
