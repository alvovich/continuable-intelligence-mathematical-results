import TreeSlides.Valve3Route

/-!
# Counting tokens inside and beyond the valves
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace TreeSlides

namespace Valve3

variable {K : ℕ}

/-- the part with `i` valves of the side `s` and `j` valves of the other side -/
def rho (s : Bool) (j i : ℕ) : VV K → ℕ
  | Sum.inl _ => if 1 ≤ i then 1 else 0
  | Sum.inr (s', a, l) =>
    if (if l.1 < 3 then a.1 else a.1 + 1) < (if s' = s then i else j) then 1 else 0

/-- valve `k` with its pendant path -/
def zeta (s : Bool) (k : ℕ) : VV K → ℕ
  | Sum.inl _ => 0
  | Sum.inr (s', a, l) => if s' = s ∧ a.1 = k ∧ l.1 < 3 then 1 else 0

/-- the cell before valve `k` -/
def alpha (s : Bool) (k : ℕ) : VV K → ℕ
  | Sum.inl _ => if k = 0 then 1 else 0
  | Sum.inr (s', a, l) => if s' = s ∧ a.1 + 1 = k ∧ ¬ l.1 < 3 then 1 else 0

/-- the part beyond the first `k` valves of the side `s` -/
def beta (s : Bool) (k : ℕ) : VV K → ℕ
  | Sum.inl _ => 0
  | Sum.inr (s', a, l) => if s' = s ∧ k ≤ (if l.1 < 3 then a.1 else a.1 + 1) then 1 else 0

/-- the part of the side `s` from valve `k` on -/
def lev (s : Bool) (k : ℕ) : VV K → ℕ
  | Sum.inl _ => 0
  | Sum.inr (s', a, _) => if s' = s ∧ k ≤ a.1 then 1 else 0

/-- total weight -/
def N (S : Finset (VV K)) (w : VV K → ℕ) : ℕ := ∑ v ∈ S, w v

theorem N_add (S : Finset (VV K)) (w w' : VV K → ℕ) : N S (fun v => w v + w' v) = N S w + N S w' :=
  Finset.sum_add_distrib

theorem N_mono (S : Finset (VV K)) {w w' : VV K → ℕ} (h : ∀ v, w v ≤ w' v) : N S w ≤ N S w' :=
  Finset.sum_le_sum fun v _ => h v

theorem rho_succ (s : Bool) (j i : ℕ) (v : VV K) :
    rho s j (i + 1) v = rho s j i v + alpha s i v + zeta s i v := by
  rcases v with k | ⟨s', a, l⟩
  · simp only [rho, alpha, zeta]
    split_ifs <;> omega
  · simp only [rho, alpha, zeta]
    by_cases hs : s' = s <;> by_cases hl : l.1 < 3 <;> simp only [hs, hl, if_true, if_false,
      true_and, false_and, and_true, not_true, not_false_iff, and_false] <;> split_ifs <;> omega

theorem rho_zero_succ (s : Bool) (j : ℕ) (v : VV K) :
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
      by_cases hl : l.1 < 3 <;> simp only [hs, hl, if_true, if_false, true_and, and_true,
        not_true, not_false_iff, and_false] <;> split_ifs <;> omega

theorem rho_swap (s : Bool) {j i : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (v : VV K) :
    rho s j i v = rho (!s) i j v := by
  rcases v with k | ⟨s', a, l⟩
  · simp [rho, hi, hj]
  · simp only [rho]
    cases s <;> cases s' <;> simp

theorem rho_beta (s : Bool) {j i : ℕ} (hi : 1 ≤ i) (v : VV K) :
    rho s j i v + beta s i v + beta (!s) j v = 1 := by
  rcases v with k | ⟨s', a, l⟩
  · simp [rho, beta, hi]
  · simp only [rho, beta]
    generalize (if l.1 < 3 then a.1 else a.1 + 1) = b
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

theorem lev_zero (s : Bool) {j : ℕ} (v : VV K) :
    lev s 0 v = rho (!s) j 0 v + beta s j v := by
  rcases v with k | ⟨s', a, l⟩
  · simp [rho, beta, lev]
  · simp only [rho, beta, lev]
    generalize (if l.1 < 3 then a.1 else a.1 + 1) = b
    by_cases hs : s' = s
    · have h2 : s ≠ !s := by cases s <;> simp
      simp only [hs, h2, true_and, if_false]
      split_ifs <;> omega
    · have : s' = !s := by cases s <;> cases s' <;> simp_all
      subst this
      simp

theorem lev_ge_succ (s : Bool) (k : ℕ) (v : VV K) : lev s (k + 1) v + zeta s k v + alpha s (k + 1) v ≤ lev s k v := by
  rcases v with i | ⟨s', a, l⟩
  · simp [zeta, lev, alpha]
  · simp only [zeta, lev, alpha]
    by_cases hs : s' = s <;> simp only [hs, true_and, false_and, if_false] <;>
      (try split_ifs) <;> omega

theorem lev_ge_beta (s : Bool) (k : ℕ) (v : VV K) : beta s (k + 1) v + zeta s k v ≤ lev s k v := by
  rcases v with i | ⟨s', a, l⟩
  · simp [zeta, lev, beta]
  · simp only [zeta, lev, beta]
    by_cases hs : s' = s <;> simp only [hs, true_and, false_and, if_false] <;>
      (try split_ifs) <;> omega

theorem beta_ge_succ (s : Bool) (k : ℕ) (v : VV K) :
    beta s (k + 1) v + zeta s k v + (if k = 0 then 0 else alpha s k v) ≤ beta s k v := by
  rcases v with i | ⟨s', a, l⟩
  · simp [zeta, beta, alpha]
  · simp only [zeta, beta, alpha]
    by_cases hs : s' = s <;> simp only [hs, true_and, false_and, if_false] <;>
      (try split_ifs) <;> omega

/-- The edges between the inside and the outside. -/
theorem rho_edge {s : Bool} {j i : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {u v : VV K} (h : E u v)
    (hne : rho s j i u ≠ rho s j i v) : ∃ s' a, u = n s' a 3 ∧ v = n s' a 0 ∧
      a.1 + 1 = (if s' = s then i else j) ∧ rho s j i u = 0 := by
  have hc : ∀ s' : Bool, 1 ≤ (if s' = s then i else j) := fun s' => by split <;> assumption
  cases h with
  | x s' a =>
    refine ⟨s', a, rfl, rfl, ?_⟩
    simp only [rho] at hne ⊢
    simp only [show ¬ ((3 : Fin 7).1 < 3) by decide, show (0 : Fin 7).1 < 3 by decide, if_true,
      if_false] at hne ⊢
    generalize (if s' = s then i else j) = b at *
    split_ifs at hne ⊢ <;> omega
  | z s' a =>
    exfalso
    apply hne
    rcases pred_cases s' a with ⟨h0, h⟩ | ⟨b, hb, h⟩ <;> rw [h]
    · have := hc s'
      rcases cend_cases (K := K) s' with h | h <;> rw [h] <;> simp [rho, hi, h0] <;> omega
    · simp [rho, hb]
  | _ => simp [rho] at hne

theorem rho_adj {s : Bool} {j i : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {u v : VV K} (h : (G K).Adj u v)
    (hlt : rho s j i v < rho s j i u) : ∃ s' a, u = n s' a 0 ∧
      a.1 + 1 = (if s' = s then i else j) := by
  rcases h with h | h
  · obtain ⟨s', a, _, _, _, h0⟩ := rho_edge hi hj h hlt.ne'
    omega
  · obtain ⟨s', a, _, h1, h2, _⟩ := rho_edge hi hj h hlt.ne
    exact ⟨s', a, h1, h2⟩

theorem slide_N {S T : Finset (VV K)} (h : Slide (G K) 3 S T) : ∃ u v, (G K).Adj u v ∧ u ∈ S ∧
    v ∉ S ∧ u ∉ T ∧ v ∈ T ∧ (∀ x, x ≠ u → x ∈ S → x ∈ T) ∧ ∀ w, N T w + w u = N S w + w v := by
  obtain ⟨_, _, u, v, hadj, hu, hv, rfl⟩ := h
  refine ⟨u, v, hadj, hu, hv, by simp [hadj.ne], by simp, fun x hx hxS => by simp [hx, hxS], ?_⟩
  intro w
  unfold N
  rw [Finset.sum_insert (by simp [hv]), add_assoc, Finset.sum_erase_add _ _ hu, add_comm]

/-- the spine vertex of valve `k` is occupied -/
def occ (s : Bool) (k : ℕ) (S : Finset (VV K)) : Prop := ∀ a : Fin K, a.1 = k → n s a 0 ∈ S

theorem le_N {S : Finset (VV K)} {w : VV K → ℕ} {v : VV K} (hv : v ∈ S) : w v ≤ N S w :=
  Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hv

theorem two_le_N {S : Finset (VV K)} {w : VV K → ℕ} {u v : VV K} (hne : u ≠ v) (hu : u ∈ S)
    (hv : v ∈ S) : w u + w v ≤ N S w := by
  rw [← Finset.sum_pair hne]
  exact Finset.sum_le_sum_of_subset (by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption)

/-- F1 -/
theorem one_le_zeta {S : Finset (VV K)} (hS : IsPVC (G K) 3 S) (s : Bool) {k : ℕ} (hk : k < K) :
    1 ≤ N S (zeta s k) := by
  have h := tok_of hS (a := n s ⟨k, hk⟩ 1) (b := n s ⟨k, hk⟩ 0) (c := n s ⟨k, hk⟩ 2)
    (Or.inl (E.q1 _ _)) (Or.inr (E.q2 _ _)) (by simp)
  rcases h with h | h | h
  all_goals exact le_trans (by simp [zeta]) (le_N (w := zeta s k) h)

/-- F1 for the cells between two valves -/
theorem one_le_alpha {S : Finset (VV K)} (hS : IsPVC (G K) 3 S) (s : Bool) {k : ℕ} (hk : k ≤ K) :
    1 ≤ N S (alpha s k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · have h := tok_of hS (a := c 3) (b := c 1) (c := c 0) (Or.inl E.c3) (Or.inr E.c0) (by simp)
    rcases h with h | h | h
    all_goals exact le_trans (by simp [alpha]) (le_N (w := alpha s 0) h)
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h := tok_of hS (a := n s ⟨k, by omega⟩ 4) (b := n s ⟨k, by omega⟩ 3)
      (c := n s ⟨k, by omega⟩ 5) (Or.inl (E.h _ _)) (Or.inr (E.y _ _)) (by simp)
    rcases h with h | h | h
    all_goals exact le_trans (by simp [alpha]) (le_N (w := alpha s (k + 1)) h)

/-- F2 -/
theorem three_le {S : Finset (VV K)} (hS : IsPVC (G K) 3 S) {s : Bool} {a : Fin K}
    (ha : n s a 0 ∉ S) : 3 ≤ N S (alpha s a.1) + N S (zeta s a.1) := by
  have hz := one_le_zeta hS s a.2
  have hA := one_le_alpha hS s a.2.le
  by_cases h12 : n s a 1 ∈ S ∧ n s a 2 ∈ S
  · have := two_le_N (w := zeta s a.1) (by simp) h12.1 h12.2
    simp [zeta] at this
    omega
  · have hp : pred s a ∈ S := by
      have hE := E.z s a
      by_cases h1 : n s a 1 ∈ S
      · have h := tok_of hS (a := n s a 2) (b := n s a 0) (c := pred s a) (Or.inl (E.q2 _ _))
          (Or.inl hE) (by
            rcases pred_cases s a with ⟨_, e⟩ | ⟨b, _, e⟩ <;> rw [e]
            · rcases cend_cases (K := K) s with e | e <;> rw [e] <;> simp
            · simp)
        tauto
      · have h := tok_of hS (a := n s a 1) (b := n s a 0) (c := pred s a) (Or.inl (E.q1 _ _))
          (Or.inl hE) (by
            rcases pred_cases s a with ⟨_, e⟩ | ⟨b, _, e⟩ <;> rw [e]
            · rcases cend_cases (K := K) s with e | e <;> rw [e] <;> simp
            · simp)
        tauto
    have h2 : 2 ≤ N S (alpha s a.1) := by
      have key : ∀ v : VV K, v ∈ S → v ≠ pred s a → alpha s a.1 v = 1 →
          alpha s a.1 (pred s a) = 1 → 2 ≤ N S (alpha s a.1) := by
        intro v hv hne e1 e2
        have := two_le_N (w := alpha s a.1) hne hv hp
        omega
      rcases pred_cases s a with ⟨h0, e⟩ | ⟨b, hb, e⟩
      · have hp1 : alpha s a.1 (pred s a) = 1 := by
          rw [e]; rcases cend_cases (K := K) s with e | e <;> rw [e] <;> simp [alpha, h0]
        have hc : ∃ i : Fin 4, c i ≠ pred s a ∧ c i ∈ S := by
          rcases cend_cases (K := K) s with e' | e'
          · rw [e, e']
            rcases tok_of hS (a := c 3) (b := c 1) (c := c 2) (Or.inl E.c3) (Or.inr E.c2)
              (by simp) with h | h | h
            · exact ⟨3, by simp, h⟩
            · exact ⟨1, by simp, h⟩
            · exact ⟨2, by simp, h⟩
          · rw [e, e']
            rcases tok_of hS (a := c 3) (b := c 1) (c := c 0) (Or.inl E.c3) (Or.inr E.c0)
              (by simp) with h | h | h
            · exact ⟨3, by simp, h⟩
            · exact ⟨1, by simp, h⟩
            · exact ⟨0, by simp, h⟩
        obtain ⟨i, hi, hiS⟩ := hc
        exact key _ hiS hi (by simp [alpha, h0]) hp1
      · have hp1 : alpha s a.1 (pred s a) = 1 := by rw [e]; simp [alpha, hb]
        rcases tok_of hS (a := n s b 4) (b := n s b 3) (c := n s b 5) (Or.inl (E.h _ _))
          (Or.inr (E.y _ _)) (by simp) with h | h | h
        all_goals exact key _ h (by rw [e]; simp) (by simp [alpha, hb]) hp1
    omega

theorem N_rho_succ (S : Finset (VV K)) (s : Bool) (j i : ℕ) :
    N S (rho s j (i + 1)) = N S (rho s j i) + N S (alpha s i) + N S (zeta s i) := by
  rw [← N_add, ← N_add]
  exact Finset.sum_congr rfl fun v _ => rho_succ s j i v

theorem N_rho_swap (S : Finset (VV K)) (s : Bool) {j i : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    N S (rho s j i) = N S (rho (!s) i j) :=
  Finset.sum_congr rfl fun v _ => rho_swap s hi hj v

theorem base_le {S : Finset (VV K)} (hS : IsPVC (G K) 3 S) (s : Bool) : ∀ {j : ℕ}, j ≤ K →
    2 * j ≤ N S (rho s j 0) + 1 := by
  intro j
  induction j with
  | zero => intro _; omega
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := one_le_zeta hS (!s) (k := j) (by omega)
    have h3 : N S (rho s (j + 1) 0) = N S (rho s j 0) + N S (zeta (!s) j) +
        N S (fun v => if j = 0 then 0 else alpha (!s) j v) := by
      rw [← N_add, ← N_add]
      exact Finset.sum_congr rfl fun v _ => rho_zero_succ s j v
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · omega
    · have h4 := one_le_alpha hS (!s) (k := j) (by omega)
      have h5 : N S (fun v => if j = 0 then 0 else alpha (!s) j v) = N S (alpha (!s) j) := by
        simp only [show j ≠ 0 by omega, if_false]
      omega

/-- the increments do not depend on the other side -/
theorem N_rho_wall (S : Finset (VV K)) (s : Bool) (j j' p : ℕ) : ∀ i : ℕ, p ≤ i →
    N S (rho s j i) + N S (rho s j' p) = N S (rho s j' i) + N S (rho s j p) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => rw [add_comm]
  | succ i _ ih => rw [N_rho_succ, N_rho_succ]; omega

/-- a free spine vertex costs a toll -/
theorem toll_free {S : Finset (VV K)} (hS : IsPVC (G K) 3 S) {s : Bool} (j : ℕ) {a : Fin K}
    (ha : n s a 0 ∉ S) : N S (rho s j a.1) + 3 ≤ N S (rho s j (a.1 + 1)) := by
  have h1 := three_le hS ha
  rw [N_rho_succ]
  omega

/-- a trajectory -/
structure Tr (f : ℕ → Finset (VV K)) (M : ℕ) : Prop where
  pvc : ∀ t ≤ M, IsPVC (G K) 3 (f t)
  step : ∀ t < M, Slide (G K) 3 (f t) (f (t + 1))

theorem toll {f : ℕ → Finset (VV K)} {M : ℕ} (hf : Tr f M) {s : Bool} {j i τ : ℕ} (hτ : τ ≤ M)
    (hj : 1 ≤ j) (hjK : j ≤ K) (hwall : ∀ t ≤ τ, occ (!s) (j - 1) (f t))
    (h0 : ∀ i' ≤ i, 2 * j + 3 * i' ≤ N (f 0) (rho s j i') + 1) :
    ∀ i' ≤ i, ∀ t ≤ τ, 2 * j + 3 * i' ≤ N (f t) (rho s j i') + 1 := by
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
theorem closed {f : ℕ → Finset (VV K)} {M : ℕ} (hf : Tr f M) {s : Bool} {j i : ℕ} (hi : 1 ≤ i)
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
        a.1 + 1 = (if s' = s then i else j) → n s' a 0 ∈ f r := by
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
theorem wall {f : ℕ → Finset (VV K)} {M : ℕ} (hf : Tr f M) (hX : AllZ (f 0)) {s : Bool} {j i : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hiK : i ≤ K)
    (h1 : N (f 0) (rho s j i) + 1 < 2 * i + 3 * j)
    (h2 : ∀ j' ≤ j - 1, 2 * i + 3 * j' ≤ N (f 0) (rho (!s) i j') + 1) :
    ∀ t ≤ M, (∀ r < t, occ s (i - 1) (f r)) → ∀ r ≤ t, occ (!s) (j - 1) (f r) := by
  intro t
  induction t with
  | zero =>
    intro _ _ r hr a _
    rw [Nat.le_zero.1 hr]; exact hX.z _ a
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
    have hua : u = n (!s) a 0 := by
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
      rw [hua]; simp [rho]; omega
    have h7 : rho (!s) i j v ≤ 1 := by
      rcases v with k | ⟨s', b, l⟩ <;> simp only [rho] <;> split_ifs <;> omega
    omega

end Valve3

end TreeSlides
