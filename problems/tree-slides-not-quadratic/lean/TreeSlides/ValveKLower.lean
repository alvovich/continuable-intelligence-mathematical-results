import TreeSlides.ValveKCount

/-!
# The cubic lower bound
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace TreeSlides

namespace ValveK

variable {K r m : ℕ}

/-- spare tokens of the first state within `k` valves of the side `s` -/
def ex (m : ℕ) (s : Bool) (k : ℕ) : ℕ :=
  if s then min k (m + 1) + (k - (m + 1)) / 2 else (k - m) / 2

theorem N_X_zeta (s : Bool) {k : ℕ} (hk : k < K) :
    N (X K r m) (zeta s k) = 1 + (if s = true ∧ k < m + 1 then 1 else 0) := by
  have h : ∀ v : VV K r, v ∈ X K r m → zeta s k v = (if v = n s ⟨k, hk⟩ .z then 1 else 0) +
      (if v = n s ⟨k, hk⟩ (.q 0) then 1 else 0) := by
    intro v hv
    rw [X, mem_St] at hv
    rcases v with i | ⟨s', a, l⟩
    · simp [zeta]
    · simp only [stp, decide_eq_true_eq] at hv
      simp only [zeta, n, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
      rcases hv with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · simp [Lab.lv]
      · simp [Lab.lv]
      · simp [Lab.lv]
  rw [N, Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  have h0 : n s ⟨k, hk⟩ .z ∈ X K r m := by rw [X, mem_St]; simp [stp]
  have h1 : n s ⟨k, hk⟩ (.q 0) ∈ X K r m ↔ (s = true ∧ k < m + 1) := by
    rw [X, mem_St]; cases s <;> simp [stp, ff]
  simp only [h0, h1, if_true]

theorem N_X_alpha (s : Bool) {k : ℕ} (hk : k ≤ K) :
    N (X K r m) (alpha s k) = if m + 1 ≤ k ∧ s = sg (k - m) then 1 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [if_neg (by omega)]
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [X, mem_St] at hv
    rcases v with i | ⟨s', a, l⟩
    · simp [stp] at hv
    · simp [alpha]
  · have h : ∀ v : VV K r, v ∈ X K r m → alpha s k v =
        (if v = n s ⟨k - 1, by omega⟩ .x then 1 else 0) := by
      intro v hv
      rw [X, mem_St] at hv
      rcases v with i | ⟨s', a, l⟩
      · simp [alpha]; omega
      · simp only [stp, decide_eq_true_eq] at hv
        simp only [alpha, n, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
        rcases hv with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · simp [Lab.lv]
        · simp [Lab.lv]
        · have : a.1 + 1 = k ↔ a.1 = k - 1 := by omega
          simp [this, Lab.lv]
    rw [N, Finset.sum_congr rfl h, Finset.sum_ite_eq']
    have h1 : n s ⟨k - 1, by omega⟩ .x ∈ X K r m ↔ (m + 1 ≤ k ∧ s = sg (k - m)) := by
      rw [X, mem_St]
      simp only [stp, decide_eq_true_eq]
      rw [show k - 1 + 1 = k by omega]
      simp
    simp only [h1]

theorem ex_succ (s : Bool) (k : ℕ) : ex m s (k + 1) = ex m s k +
    (if m + 1 ≤ k ∧ s = sg (k - m) then 1 else 0) + (if s = true ∧ k < m + 1 then 1 else 0) := by
  cases s
  · simp only [ex, sg, Bool.false_eq_true, if_false, false_and, false_eq_decide_iff]
    split_ifs <;> omega
  · simp only [ex, sg, if_true, true_and, true_eq_decide_iff]
    split_ifs <;> omega

theorem N_X_rho (s : Bool) {j : ℕ} (hj : j ≤ K) : ∀ {i : ℕ}, i ≤ K →
    N (X K r m) (rho s j i) = i + j + ex m s i + ex m (!s) j := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : ∀ s, ex m s 0 = 0 := fun s => by cases s <;> simp [ex]
    rw [h0]
    induction j with
    | zero =>
      rw [h0]
      refine Finset.sum_eq_zero fun v hv => ?_
      rcases v with i | ⟨s', a, l⟩ <;> simp [rho]
    | succ j ih =>
      have h1 : N (X K r m) (rho s (j + 1) 0) = N (X K r m) (rho s j 0) + N (X K r m) (zeta (!s) j) +
          N (X K r m) (alpha (!s) j) := by
        rw [← N_add, ← N_add]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [rho_zero_succ]
        rcases Nat.eq_zero_or_pos j with rfl | hpos
        · rw [if_pos rfl]
          rw [X, mem_St] at hv
          rcases v with i | ⟨s', a, l⟩
          · simp [stp] at hv
          · simp [alpha]
        · rw [if_neg (by omega)]
      rw [h1, ih (by omega), N_X_zeta _ (by omega), N_X_alpha _ (by omega), ex_succ]
      omega
  | succ i ih =>
    intro hi
    rw [N_rho_succ, ih (by omega), N_X_zeta _ (by omega), N_X_alpha _ (by omega), ex_succ]
    omega

theorem X_allZ : AllZ (X K r m) := St_allZ _ _

/-- the state of phase `q` -/
structure Gq (K m p q : ℕ) (S : Finset (VV K r)) : Prop where
  pvc : IsPVC (G K r) (r + 4) S
  low : N S (rho (sg q) (m + q + 1) p) ≤ m + q + 1 + 2 * p
  all : N S (rho (sg q) (m + q + 1) (m + q)) = m + q + 1 + 2 * (m + q)
  wall : N S (beta (!sg q) (m + q + 1)) = N (X K r m) (beta (!sg q) (m + q + 1))

/-- the numbers of the first state -/
theorem X_nums {q : ℕ} (hq : 1 ≤ q) (hK : m + q + 1 ≤ K) :
    N (X K r m) (rho (sg q) (m + q + 1) (m + q)) = m + q + 1 + 2 * (m + q) ∧
    (∀ i ≤ m + q, m + q + 1 + 2 * i ≤ N (X K r m) (rho (sg q) (m + q + 1) i)) ∧
    (∀ j ≤ m + q + 1, m + q + 2 * j ≤ N (X K r m) (rho (!sg q) (m + q) j) + 1) ∧
    (∀ j ≤ m + q, m + q + 2 * j ≤ N (X K r m) (rho (!sg q) (m + q) j)) ∧
    ∀ i, i < m + q → m + q + 1 + 2 * i < N (X K r m) (rho (sg q) (m + q + 1) i) := by
  have hq2 := Nat.mod_two_eq_zero_or_one q
  have hs : (sg q = true ∧ q % 2 = 0) ∨ (sg q = false ∧ q % 2 = 1) := by
    unfold sg; rcases hq2 with h | h <;> simp [h]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [N_X_rho _ (by omega) (by omega)]
    rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> simp [ex] <;> omega
  · intro i hi
    rw [N_X_rho _ (by omega) (by omega)]
    rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> simp [ex] <;> omega
  · intro j hj
    rw [N_X_rho _ (by omega) (by omega)]
    rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> simp [ex] <;> omega
  · intro j hj
    rw [N_X_rho _ (by omega) (by omega)]
    rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> simp [ex] <;> omega
  · intro i hi
    rw [N_X_rho _ (by omega) (by omega)]
    rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> simp [ex] <;> omega

/-- the other gate during phase `q` -/
theorem phase_wall {f : ℕ → Finset (VV K r)} {M : ℕ} (hf : Tr f M) (h0 : f 0 = X K r m) {q : ℕ}
    (hq : 1 ≤ q) (hK : m + q + 1 ≤ K) : ∀ t ≤ M, (∀ r < t, occ (sg q) (m + q - 1) (f r)) →
    ∀ r ≤ t, occ (!sg q) (m + q) (f r) := by
  obtain ⟨n1, _, _, n4, _⟩ := X_nums (r := r) (m := m) hq hK
  refine wall hf (by rw [h0]; exact X_allZ) (s := sg q) (j := m + q + 1) (i := m + q) (by omega)
    (by omega) (by omega) ?_ ?_
  · rw [h0, n1]; omega
  · intro j hj; rw [h0]; exact n4 j (by omega)

/-- Tokens beyond a closed gate stay beyond it. -/
theorem beta_closed {f : ℕ → Finset (VV K r)} {M : ℕ} (hf : Tr f M) {s : Bool} {k : ℕ} (hk : 1 ≤ k) :
    ∀ t ≤ M, (∀ r ≤ t, occ s (k - 1) (f r)) → N (f t) (beta s k) = N (f 0) (beta s k) := by
  intro t
  induction t with
  | zero => intro _ _; rfl
  | succ t ih =>
    intro hM h
    rw [← ih (by omega) fun r hr => h r (by omega)]
    obtain ⟨u, v, hadj, hu, hv, hu', hv', _, hN⟩ := slide_N (hf.step t (by omega))
    have h2 := hN (beta s k)
    have key : ∀ u v : VV K r, E u v → (∀ a : Fin K, a.1 = k - 1 → v ≠ n s a .z) →
        beta s k u = beta s k v := by
      intro u v hE hn
      cases hE with
      | x s' a =>
        by_cases hs : s' = s
        · subst hs
          have : a.1 ≠ k - 1 := fun e => hn a e rfl
          simp only [beta]
          simp only [Lab.lv, one_ne_zero, if_true, if_false, true_and]
          split_ifs <;> omega
        · simp [beta, hs]
      | z s' a =>
        rcases pred_cases s' a with ⟨h0, h⟩ | ⟨b, hb, h⟩ <;> rw [h]
        · rcases cend_cases (K := K) (r := r) s' with h | h <;> rw [h] <;> simp [beta, h0, Lab.lv] <;> omega
        · simp [beta, hb, Lab.lv]
      | _ => simp [beta, Lab.lv]
    have hv1 : ∀ a : Fin K, a.1 = k - 1 → v ≠ n s a .z := fun a ha e =>
      hv (e ▸ h t (by omega) a ha)
    have hu1 : ∀ a : Fin K, a.1 = k - 1 → u ≠ n s a .z := fun a ha e =>
      hu' (e ▸ h (t + 1) le_rfl a ha)
    have : beta s k u = beta s k v := by
      rcases hadj with hE | hE
      · exact key _ _ hE hv1
      · exact (key _ _ hE hu1).symm
    omega

open Classical in
/-- Before lock `q` is opened, phase `q` is passed. -/
theorem exists_Gq {f : ℕ → Finset (VV K r)} {M : ℕ} (hf : Tr f M) (h0 : f 0 = X K r m) {p q : ℕ}
    (hq : 1 ≤ q) (hK : m + q + 1 ≤ K) (hp : p < m + q) {t₀ : ℕ} (ht₀ : t₀ ≤ M)
    (hopen : ¬ occ (sg q) (m + q - 1) (f t₀)) : ∃ u ≤ t₀, Gq K m p q (f u) := by
  obtain ⟨n1, n2, _, _, n5⟩ := X_nums (r := r) (m := m) hq hK
  have hex : ∃ t, ¬ occ (sg q) (m + q - 1) (f t) := ⟨t₀, hopen⟩
  set τ := Nat.find hex with hτdef
  have hτ : ¬ occ (sg q) (m + q - 1) (f τ) := Nat.find_spec hex
  have hmin : ∀ r < τ, occ (sg q) (m + q - 1) (f r) := fun r hr => by
    by_contra h; exact Nat.find_min hex hr h
  have hτ₀ : τ ≤ t₀ := Nat.find_min' hex hopen
  have hw := phase_wall hf h0 hq hK τ (by omega) hmin
  have htoll := toll hf (s := sg q) (j := m + q + 1) (i := m + q) (τ := τ) (by omega) (by omega) hK
    hw (by rw [h0]; exact n2)
  have hτ1 : 1 ≤ τ := by
    by_contra h
    have h : τ = 0 := by omega
    apply hτ
    rw [h, h0]
    intro a _
    exact X_allZ _ a
  -- the number inside up to the opening
  have hall : ∀ r ≤ τ, N (f r) (rho (sg q) (m + q + 1) (m + q)) = m + q + 1 + 2 * (m + q) := by
    intro r hr
    rcases Nat.lt_or_ge r τ with h | h
    · rw [closed hf (by omega) (by omega) (t₀ := 0) r (Nat.zero_le _) (by omega)
        fun r' _ h' => ⟨hmin r' (by omega), hw r' (by omega)⟩, h0, n1]
    · obtain rfl : r = τ := by omega
      have h1 : N (f (τ - 1)) (rho (sg q) (m + q + 1) (m + q)) = m + q + 1 + 2 * (m + q) := by
        rw [closed hf (by omega) (by omega) (t₀ := 0) (τ - 1) (Nat.zero_le _) (by omega)
          fun r' _ h' => ⟨hmin r' (by omega), hw r' (by omega)⟩, h0, n1]
      have hstep := hf.step (τ - 1) (by omega)
      rw [show τ - 1 + 1 = τ by omega] at hstep
      obtain ⟨u, v, _, hu, _, _, _, hkeep, hN⟩ := slide_N hstep
      have h2 := htoll (m + q) le_rfl τ le_rfl
      have h3 : ∃ a : Fin K, a.1 = m + q - 1 ∧ u = n (sg q) a .z := by
        by_contra hno
        push Not at hno
        apply hτ
        intro a ha
        exact hkeep _ (hno a ha).symm (hmin (τ - 1) (by omega) a ha)
      obtain ⟨a, ha, hua⟩ := h3
      have h4 := hN (rho (sg q) (m + q + 1) (m + q))
      have h6 : rho (sg q) (m + q + 1) (m + q) u = 1 := by
        rw [hua]; simp [rho, Lab.lv]; omega
      have h7 : rho (sg q) (m + q + 1) (m + q) v ≤ 1 := by
        rcases v with k | ⟨s', b, l⟩ <;> simp only [rho] <;> split_ifs <;> omega
      omega
  -- the descent
  have hdesc : ∀ i, p ≤ i → i < m + q → (∃ u ≤ τ, N (f u) (rho (sg q) (m + q + 1) i) ≤
      m + q + 1 + 2 * i) → ∃ u ≤ τ, N (f u) (rho (sg q) (m + q + 1) p) ≤ m + q + 1 + 2 * p := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _ h; exact h
    | succ i hi ih =>
      intro hilt hu
      refine ih (by omega) ?_
      obtain ⟨u, huτ, hu⟩ := hu
      have hfree : ∃ r, r ≤ u ∧ ¬ occ (sg q) i (f r) := by
        by_contra hno
        push Not at hno
        have := closed hf (s := sg q) (j := m + q + 1) (i := i + 1) (by omega) (by omega) (t₀ := 0)
          u (Nat.zero_le _) (by omega) fun r' _ h' => ⟨hno r' h', hw r' (by omega)⟩
        rw [h0] at this
        have h5 := n5 (i + 1) (by omega)
        omega
      -- the last time at which the spine vertex is free
      obtain ⟨r, hr, hrfree, hrlast⟩ : ∃ r ≤ u, ¬ occ (sg q) i (f r) ∧
          ∀ r', r < r' → r' ≤ u → occ (sg q) i (f r') := by
        refine ⟨Nat.findGreatest (fun r => ¬ occ (sg q) i (f r)) u, Nat.findGreatest_le _, ?_, ?_⟩
        · obtain ⟨r, hr, hr'⟩ := hfree
          exact Nat.findGreatest_spec (P := fun r => ¬ occ (sg q) i (f r)) hr hr'
        · intro r' h1 h2
          have := Nat.findGreatest_is_greatest h1 h2
          exact not_not.1 this
      have hNr : N (f r) (rho (sg q) (m + q + 1) (i + 1)) ≤ m + q + 1 + 2 * (i + 1) := by
        rcases Nat.lt_or_ge r u with hlt | hge
        · have h1 := closed hf (s := sg q) (j := m + q + 1) (i := i + 1) (by omega) (by omega)
            (t₀ := r + 1) u (by omega) (by omega) fun r' h1 h2 => ⟨hrlast r' (by omega) h2,
              hw r' (by omega)⟩
          obtain ⟨x, v, _, _, hv, _, hv', hkeep, hN⟩ := slide_N (hf.step r (by omega))
          have h3 : ∃ a : Fin K, a.1 = i ∧ v = n (sg q) a .z := by
            unfold occ at hrfree
            push Not at hrfree
            obtain ⟨a, ha, hno⟩ := hrfree
            refine ⟨a, ha, ?_⟩
            have hin := hrlast (r + 1) (by omega) (by omega) a ha
            by_contra hne
            have hback := slide_N (slide_symm (hf.step r (by omega)))
            obtain ⟨x', v', _, hx1, hx2, hx3, hx4, hk', _⟩ := hback
            have hx'v : x' = v := by
              by_contra hne'
              exact hv (hk' v (fun e => hne' e.symm) hv')
            exact hno (hk' _ (by rw [hx'v]; exact fun e => hne e.symm) hin)
          obtain ⟨a, ha, hva⟩ := h3
          have h4 := hN (rho (sg q) (m + q + 1) (i + 1))
          have h6 : rho (sg q) (m + q + 1) (i + 1) v = 1 := by
            rw [hva]; simp [rho, Lab.lv]; omega
          have h7 : rho (sg q) (m + q + 1) (i + 1) x ≤ 1 := by
            rcases x with k | ⟨s', b, l⟩ <;> simp only [rho] <;> split_ifs <;> omega
          omega
        · obtain rfl : r = u := by omega
          exact hu
      unfold occ at hrfree
      push Not at hrfree
      obtain ⟨a, ha, hno⟩ := hrfree
      have h8 := toll_free (hf.pvc r (by omega)) (m + q + 1) hno
      rw [ha] at h8
      exact ⟨r, by omega, by omega⟩
  have hstart : ∃ u ≤ τ, N (f u) (rho (sg q) (m + q + 1) (m + q - 1)) ≤
      m + q + 1 + 2 * (m + q - 1) := by
    refine ⟨τ, le_rfl, ?_⟩
    have h1 := hτ
    unfold occ at h1
    push Not at h1
    obtain ⟨a, ha, hno⟩ := h1
    have h8 := toll_free (hf.pvc τ (by omega)) (m + q + 1) hno
    rw [ha, show m + q - 1 + 1 = m + q by omega, hall τ le_rfl] at h8
    omega
  obtain ⟨u, hu, hlow⟩ := hdesc (m + q - 1) (by omega) (by omega) hstart
  refine ⟨u, by omega, hf.pvc u (by omega), hlow, hall u hu, ?_⟩
  rw [beta_closed hf (by omega) u (by omega) fun r hr => hw r (by omega), h0]

/-- Phase `q + 1` needs the opening of lock `q`. -/
theorem opened {f : ℕ → Finset (VV K r)} {M : ℕ} (hf : Tr f M) (h0 : f 0 = X K r m) {p q : ℕ}
    (hq : 1 ≤ q) (hK : m + (q + 1) + 1 ≤ K) (hp1 : 1 ≤ p) (hp : p < m + q) {u : ℕ} (hu : u ≤ M)
    (hG : Gq K m p (q + 1) (f u)) : ∃ t ≤ u, ¬ occ (sg q) (m + q - 1) (f t) := by
  by_contra hno
  push Not at hno
  obtain ⟨n1, _, _, n4, _⟩ := X_nums (r := r) (m := m) hq (by omega : m + q + 1 ≤ K)
  have hw := phase_wall hf h0 hq (by omega) u hu fun r hr => hno r (by omega)
  have h1 := closed hf (s := sg q) (j := m + q + 1) (i := m + q) (by omega) (by omega) (t₀ := 0) u
    (Nat.zero_le _) hu fun r _ hr => ⟨hno r hr, hw r hr⟩
  rw [h0, n1, N_rho_swap _ _ (by omega) (by omega)] at h1
  have h2 := toll hf (s := !sg q) (j := m + q) (i := m + q) (τ := u) hu (by omega) (by omega)
    (by rw [Bool.not_not]; exact hno) (by rw [h0]; exact n4) p (by omega) u le_rfl
  have h3 := hG.low
  have h4 := hG.all
  rw [sg_succ] at h3 h4
  have h5 := N_rho_wall (f u) (!sg q) (m + q) (m + (q + 1) + 1) p (m + (q + 1)) (by omega)
  rw [show m + (q + 1) = m + q + 1 by omega] at h3 h4 h5
  omega

/-- position, capped at `p` -/
def pos (p : ℕ) (s : Bool) : VV K r → ℕ
  | Sum.inl _ => 0
  | Sum.inr (s', a, _) => if s' = s then min (a.1 + 1) p else 0

theorem pos_eq (p : ℕ) (s : Bool) (v : VV K r) : pos p s v = ∑ l ∈ Finset.range p, lev s l v := by
  rcases v with k | ⟨s', a, l⟩
  · simp [pos, lev]
  · simp only [pos, lev]
    by_cases hs : s' = s
    · simp only [hs, if_true, true_and]
      induction p with
      | zero => simp
      | succ p ih =>
        rw [Finset.sum_range_succ, ← ih]
        split_ifs <;> omega
    · simp [hs]

theorem N_pos (S : Finset (VV K r)) (p : ℕ) (s : Bool) :
    N S (pos p s) = ∑ l ∈ Finset.range p, N S (lev s l) := by
  unfold N
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => pos_eq p s v

theorem pos_edge (p : ℕ) (s : Bool) {u v : VV K r} (h : E u v) :
    pos p s u ≤ pos p s v + 1 ∧ pos p s v ≤ pos p s u + 1 := by
  cases h with
  | z s' a =>
    rcases pred_cases s' a with ⟨h0, h⟩ | ⟨b, hb, h⟩ <;> rw [h]
    · rcases cend_cases (K := K) (r := r) s' with h | h <;> rw [h] <;> simp only [pos, h0] <;> split_ifs <;>
        omega
    · simp only [pos]; split_ifs <;> omega
  | _ => simp [pos]

theorem pos_step {f : ℕ → Finset (VV K r)} {M : ℕ} (hf : Tr f M) (p : ℕ) (s : Bool) (u : ℕ) :
    ∀ w, u ≤ w → w ≤ M → N (f u) (pos p s) ≤ N (f w) (pos p s) + (w - u) := by
  intro w hw
  induction w, hw using Nat.le_induction with
  | base => intro _; omega
  | succ w hw ih =>
    intro hM
    have h1 := ih (by omega)
    obtain ⟨x, v, hadj, _, _, _, _, _, hN⟩ := slide_N (hf.step w (by omega))
    have h2 := hN (pos p s)
    have h3 : pos p s x ≤ pos p s v + 1 := by
      rcases hadj with h | h
      · exact (pos_edge p s h).1
      · exact (pos_edge p s h).2
    omega

theorem N_lev_low {S : Finset (VV K r)} (hS : IsPVC (G K r) (r + 4) S) (s : Bool) {p : ℕ} (hp : p ≤ K) :
    ∀ d l, l + d + 1 = p → d + 1 + N S (beta s p) ≤ N S (lev s l) := by
  intro d
  induction d with
  | zero =>
    intro l hl
    have h1 := one_le_zeta hS s (k := l) (by omega)
    have h2 : N S (fun v => beta s (l + 1) v + zeta s l v) ≤ N S (lev s l) :=
      N_mono S fun v => lev_ge_beta s l v
    rw [N_add, show l + 1 = p by omega] at h2
    omega
  | succ d ih =>
    intro l hl
    have h0 := ih (l + 1) (by omega)
    have h1 := one_le_zeta hS s (k := l) (by omega)
    have h2 : N S (fun v => lev s (l + 1) v + zeta s l v) ≤ N S (lev s l) :=
      N_mono S fun v => lev_ge_succ s l v
    rw [N_add] at h2
    omega

theorem N_lev_up {S : Finset (VV K r)} (hS : IsPVC (G K r) (r + 4) S) (s : Bool) :
    ∀ l, l ≤ K → N S (lev s l) + l ≤ N S (lev s 0) := by
  intro l
  induction l with
  | zero => intro _; omega
  | succ l ih =>
    intro hl
    have h0 := ih (by omega)
    have h1 := one_le_zeta hS s (k := l) (by omega)
    have h2 : N S (fun v => lev s (l + 1) v + zeta s l v) ≤ N S (lev s l) :=
      N_mono S fun v => lev_ge_succ s l v
    rw [N_add] at h2
    omega

theorem N_total (S : Finset (VV K r)) (s : Bool) {j i : ℕ} (hi : 1 ≤ i) :
    N S (rho s j i) + N S (beta s i) + N S (beta (!s) j) = S.card := by
  rw [← N_add, ← N_add, Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun v _ => rho_beta s hi v

theorem rho_p_le {S : Finset (VV K r)} (hS : IsPVC (G K r) (r + 4) S) (s : Bool) (j : ℕ) : ∀ p ≤ K,
    N S (rho s j 0) + p ≤ N S (rho s j p) := by
  intro p
  induction p with
  | zero => intro _; omega
  | succ p ih =>
    intro hp
    have h0 := ih (by omega)
    have h1 := one_le_zeta hS s (k := p) (by omega)
    rw [N_rho_succ]
    omega

/-- The distance between two consecutive phases. -/
theorem phase_dist {p q : ℕ} {S T : Finset (VV K r)} (hK : m + (q + 1) + 1 ≤ K)
    (hp1 : 1 ≤ p) (hp : 2 * p ≤ m + q) (hq : 1 ≤ q) (hSX : S.card = (X K r m).card)
    (hS : Gq K m p q S) (hT : Gq K m p (q + 1) T) :
    N T (pos p (sg q)) + p * (m + q - 2 * p) ≤ N S (pos p (sg q)) := by
  obtain ⟨n1, _⟩ := X_nums (r := r) (m := m) hq (by omega : m + q + 1 ≤ K)
  have key : ∀ l ∈ Finset.range p, N T (lev (sg q) l) + (m + q - 2 * p) ≤ N S (lev (sg q) l) := by
    intro l hl
    rw [Finset.mem_range] at hl
    -- the state of phase `q`
    have a1 := N_lev_low hS.pvc (sg q) (p := p) (by omega) (p - 1 - l) l (by omega)
    have a2 := N_total S (sg q) (j := m + q + 1) (i := p) hp1
    have a3 := hS.low
    have a4 := hS.wall
    have a5 := N_total (X K r m) (sg q) (j := m + q + 1) (i := m + q) (by omega)
    have a6 : N (X K r m) (beta (sg q) (m + q + 2)) + 2 ≤ N (X K r m) (beta (sg q) (m + q)) := by
      have b1 := N_X_zeta (K := K) (r := r) (m := m) (sg q) (k := m + q) (by omega)
      have b2 := N_X_zeta (K := K) (r := r) (m := m) (sg q) (k := m + q + 1) (by omega)
      have b3 : N (X K r m) (fun v => beta (sg q) (m + q + 1) v + zeta (sg q) (m + q) v) ≤
          N (X K r m) (beta (sg q) (m + q)) := N_mono _ fun v => beta_ge_succ _ _ v
      have b4 : N (X K r m) (fun v => beta (sg q) (m + q + 1 + 1) v + zeta (sg q) (m + q + 1) v) ≤
          N (X K r m) (beta (sg q) (m + q + 1)) := N_mono _ fun v => beta_ge_succ _ _ v
      rw [N_add] at b3 b4
      rw [show m + q + 2 = m + q + 1 + 1 by omega]
      omega
    -- the state of phase `q + 1`
    have c1 := N_lev_up hT.pvc (sg q) l (by omega)
    have c2 : N T (lev (sg q) 0) = N T (rho (!sg q) (m + q + 2) 0) +
        N T (beta (sg q) (m + q + 2)) := by
      rw [← N_add]
      exact Finset.sum_congr rfl fun v _ => lev_zero (sg q) v
    have c3 := rho_p_le hT.pvc (!sg q) (m + q + 2) p (by omega)
    have c4 := hT.low
    have c5 := hT.wall
    rw [sg_succ, show m + (q + 1) + 1 = m + q + 2 by omega] at c4 c5
    rw [Bool.not_not] at c5
    omega
  rw [N_pos, N_pos]
  have h := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at h
  exact h

theorem Tr.card_eq {f : ℕ → Finset (VV K r)} {M : ℕ} (hf : Tr f M) : ∀ t ≤ M,
    (f t).card = (f 0).card := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [← ih (by omega)]
    obtain ⟨u, v, _, _, _, _, _, _, hN⟩ := slide_N (hf.step t (by omega))
    have h := hN fun _ => 1
    simp only [N, ← Finset.card_eq_sum_ones] at h
    omega

/-- Opening lock `q` costs at least `(q - 1) p (m - 2 p)` slides. -/
theorem lower {f : ℕ → Finset (VV K r)} {M : ℕ} (hf : Tr f M) (h0 : f 0 = X K r m) {p : ℕ}
    (hp1 : 1 ≤ p) (hp : 2 * p ≤ m) : ∀ q, 1 ≤ q → m + q + 1 ≤ K → ∀ t₀ ≤ M,
    ¬ occ (sg q) (m + q - 1) (f t₀) →
    ∃ u ≤ t₀, Gq K m p q (f u) ∧ (q - 1) * (p * (m - 2 * p)) ≤ u := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base =>
    intro hK t₀ ht₀ ho
    obtain ⟨u, hu, hG⟩ := exists_Gq hf h0 (p := p) le_rfl hK (by omega) ht₀ ho
    exact ⟨u, hu, hG, by simp⟩
  | succ q hq ih =>
    intro hK t₀ ht₀ ho
    obtain ⟨w, hw, hG⟩ := exists_Gq hf h0 (p := p) (by omega) hK (by omega) ht₀ ho
    obtain ⟨t, ht, ho'⟩ := opened hf h0 hq hK hp1 (by omega) (by omega) hG
    obtain ⟨u, hu, hGu, hlen⟩ := ih (by omega) t (by omega) ho'
    refine ⟨w, hw, hG, ?_⟩
    have h1 := phase_dist hK hp1 (by omega) hq (by rw [hf.card_eq u (by omega), h0]) hGu hG
    have h2 := pos_step hf p (sg q) u w (by omega) (by omega)
    have h3 : p * (m - 2 * p) ≤ p * (m + q - 2 * p) := Nat.mul_le_mul_left _ (by omega)
    have h4 : (q + 1 - 1) * (p * (m - 2 * p)) =
        (q - 1) * (p * (m - 2 * p)) + p * (m - 2 * p) := by
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    omega

theorem exists_Tr {M : ℕ} {S T : Finset (VV K r)} (h : Route (G K r) (r + 4) M S T) :
    ∃ f : ℕ → Finset (VV K r), Tr f M ∧ f 0 = S ∧ f M = T := by
  induction h with
  | @nil S hS => exact ⟨fun _ => S, ⟨fun _ _ => hS, fun t ht => absurd ht (by omega)⟩, rfl, rfl⟩
  | @cons M S S₁ T h1 _ ih =>
    obtain ⟨f, hf, f0, fM⟩ := ih
    refine ⟨fun t => if t = 0 then S else f (t - 1), ⟨?_, ?_⟩, by simp, by simp [fM]⟩
    · intro t ht
      by_cases h0 : t = 0
      · simp only [h0, if_true]; exact h1.1
      · simp only [h0, if_false]; exact hf.pvc _ (by omega)
    · intro t ht
      by_cases h0 : t = 0
      · subst h0
        simp only [if_true, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          if_false, f0]
        exact h1
      · simp only [h0, if_false, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        have := hf.step (t - 1) (by omega)
        rwa [show t - 1 + 1 = t by omega] at this

/-- **Cubic lower bound, every `k ≥ 4`.** For every `p ≥ 1` some tree on
`(16 k - 8) p + (13 k - 7)` vertices has reachable `k`-PVCs such that every route between them has
at least `p ^ 3` slides. -/
theorem cubic_lower (k : ℕ) (hk : 4 ≤ k) (p : ℕ) (hp : 1 ≤ p) : ∃ (V : Type) (_ : Fintype V)
    (_ : DecidableEq V) (H : SimpleGraph V) (S T : Finset V), H.IsTree ∧
      Fintype.card V = (16 * k - 8) * p + (13 * k - 7) ∧
      Reachable H k S T ∧ ∀ M, Route H k M S T → p ^ 3 ≤ M := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 4 := ⟨k - 4, by omega⟩
  obtain ⟨Y, hR, hY⟩ := exists_open (K := 4 * p + 3) (r := r) (m := 3 * p) (by omega) (p + 1)
    (by omega) (by omega) ⟨4 * p, by omega⟩ (by simp only; omega)
  refine ⟨VV (4 * p + 3) r, inferInstance, inferInstance, G _ _, X _ _ (3 * p), Y, isTree, ?_, hR,
    ?_⟩
  · rw [card_VV, show 16 * (r + 4) - 8 = 16 * r + 56 by omega,
      show 13 * (r + 4) - 7 = 13 * r + 45 by omega]
    ring
  · intro M hM
    obtain ⟨f, hf, f0, fM⟩ := exists_Tr hM
    obtain ⟨u, hu, _, hlen⟩ := lower hf f0 (p := p) hp (by omega) (p + 1) (by omega) (by omega) M
      le_rfl (by
        rw [fM]
        intro h
        exact hY (h _ (by simp only; omega)))
    have : (p + 1 - 1) * (p * (3 * p - 2 * p)) = p ^ 3 := by
      rw [show 3 * p - 2 * p = p by omega, Nat.add_sub_cancel]; ring
    omega

/-- **Quadratically many slides do not suffice on trees, for every `k ≥ 4`.** -/
theorem not_quadratic (k : ℕ) (hk : 4 ≤ k) : ¬ ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (H : SimpleGraph V), H.IsTree → ∀ S T : Finset V, Reachable H k S T →
      ∃ M, M ≤ C * Fintype.card V ^ 2 ∧ Route H k M S T := by
  rintro ⟨C, hC⟩
  set D := (29 * k) ^ 2 * C with hD
  set p := D + 1 with hpdef
  obtain ⟨V, i1, i2, H, S, T, hT, hcard, hR, hlow⟩ := cubic_lower k hk p (by omega)
  obtain ⟨M, hM, hroute⟩ := hC V H hT S T hR
  have h1 := hlow M hroute
  have h2 : Fintype.card V ≤ 29 * k * p := by
    rw [hcard]
    calc (16 * k - 8) * p + (13 * k - 7) ≤ 16 * k * p + 13 * k * p :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
            ((by omega : 13 * k - 7 ≤ 13 * k * 1).trans (Nat.mul_le_mul_left _ (by omega)))
      _ = 29 * k * p := by ring
  have h3 : Fintype.card V ^ 2 ≤ (29 * k * p) ^ 2 := Nat.pow_le_pow_left h2 2
  have h4 : p ^ 3 ≤ C * (29 * k * p) ^ 2 := h1.trans (hM.trans (Nat.mul_le_mul_left _ h3))
  have h5 : C * (29 * k * p) ^ 2 = D * p ^ 2 := by rw [hD]; ring
  have h6 : p ^ 3 = D * p ^ 2 + p ^ 2 := by
    rw [hpdef]; ring
  have h7 : 0 < p ^ 2 := Nat.pow_pos (by omega)
  omega

end ValveK

end TreeSlides
