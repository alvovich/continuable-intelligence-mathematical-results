import BThreeLowerLimit.Lower

set_option autoImplicit false

namespace BThreeLowerLimit

open Finset

/-- The decreasing step function with the value `w i` between `e (i - 1)` and `e i`. -/
noncomputable def step (w : ℕ → ℝ) (e : ℕ → ℕ) (m K x : ℕ) : ℝ :=
  w (m + ((Ico m (K + 1)).filter fun i => e i ≤ x).card)

theorem step_ge {w : ℕ → ℝ} (hw : Antitone w) {e : ℕ → ℕ} (he : Monotone e) {m K i x : ℕ}
    (hi : m ≤ i) (hx : x < e i) : w i ≤ step w e m K x := by
  refine hw ?_
  have hsub : ((Ico m (K + 1)).filter fun j => e j ≤ x) ⊆ Ico m i := by
    intro j hj
    rw [mem_filter, mem_Ico] at hj
    rw [mem_Ico]
    refine ⟨hj.1.1, ?_⟩
    by_contra hij
    have := he (not_lt.1 hij)
    omega
  have := card_le_card hsub
  rw [Nat.card_Ico] at this
  omega

theorem step_le {w : ℕ → ℝ} (hw : Antitone w) {e : ℕ → ℕ} (he : Monotone e) {m K i x : ℕ}
    (hi : m ≤ i) (hiK : i ≤ K) (hx : e i ≤ x) : step w e m K x ≤ w (i + 1) := by
  refine hw ?_
  have hsub : Ico m (i + 1) ⊆ (Ico m (K + 1)).filter fun j => e j ≤ x := by
    intro j hj
    rw [mem_Ico] at hj
    rw [mem_filter, mem_Ico]
    exact ⟨⟨hj.1, by omega⟩, (he (by omega : j ≤ i)).trans hx⟩
  have := card_le_card hsub
  rw [Nat.card_Ico] at this
  omega

theorem step_le_first {w : ℕ → ℝ} (hw : Antitone w) (e : ℕ → ℕ) (m K x : ℕ) :
    step w e m K x ≤ w m :=
  hw (Nat.le_add_right _ _)

/-- The energy of the step function. -/
theorem step_energy {w : ℕ → ℝ} (hw : Antitone w) (hw0 : ∀ i, 0 ≤ w i) {e : ℕ → ℕ}
    (he : Monotone e) {a m K : ℕ} (ha : a ≤ e m) : ∀ k : ℕ, m ≤ k → k ≤ K →
    ∑ x ∈ Ico a (e k), step w e m K x ^ 2 ≤ ((e m : ℝ) - a) * w m ^ 2 +
      ∑ i ∈ Ico m k, ((e (i + 1) : ℝ) - e i) * w (i + 1) ^ 2 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    have h : ∑ x ∈ Ico a (e m), step w e m K x ^ 2 ≤ ∑ _x ∈ Ico a (e m), w m ^ 2 :=
      sum_le_sum fun x _ => pow_le_pow_left₀ (hw0 _) (step_le_first hw e m K x) 2
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub ha] at h
    simpa using h
  | succ k hk ih =>
    intro hkK
    have h1 := ih (by omega)
    have hek : e k ≤ e (k + 1) := he k.le_succ
    have hak : a ≤ e k := ha.trans (he hk)
    have h2 : ∑ x ∈ Ico (e k) (e (k + 1)), step w e m K x ^ 2 ≤
        ∑ _x ∈ Ico (e k) (e (k + 1)), w (k + 1) ^ 2 := by
      refine sum_le_sum fun x hx => pow_le_pow_left₀ (hw0 _) ?_ 2
      exact step_le hw he hk (by omega) (mem_Ico.1 hx).1
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hek] at h2
    rw [← sum_Ico_consecutive _ hak hek, sum_Ico_succ_top hk]
    linarith

/-- Summation by parts with decreasing weights. -/
theorem abel_far {c w : ℕ → ℝ} {κ : ℝ} (hc : ∀ i, κ * i ≤ c i) (hw : Antitone w) {m : ℕ} :
    ∀ k : ℕ, m ≤ k → κ * ∑ i ∈ Ico m k, w i + (c k - κ * k) * w k - (c m - κ * m) * w m ≤
      ∑ i ∈ Ico m k, w i * (c (i + 1) - c i) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ico_succ_top hk, sum_Ico_succ_top hk]
    have h1 := hc (k + 1)
    have h3 := mul_le_mul_of_nonneg_left (hw k.le_succ) (sub_nonneg.2 h1)
    push_cast at h3 ⊢
    linarith

/-- The mass of the far pairs under the step function. -/
theorem far_mass (A : Set ℕ) {w : ℕ → ℝ} (hw : Antitone w) (hw0 : ∀ i, 0 ≤ w i) {m K q : ℕ} :
    ((sec A (m ^ 3 * q)).card : ℝ) * q *
      ∑ i ∈ Ico m (K + 1), w i *
        (((sec A ((i + 1) ^ 3 * q)).card : ℝ) - (sec A (i ^ 3 * q)).card) ≤
    ∑ x ∈ Ico (m ^ 3 * q) (((K + 1) ^ 3 + m ^ 3 + 1) * q),
      ((win (sec A (m ^ 3 * q) ×ˢ (sec A ((K + 1) ^ 3 * q) \ sec A (m ^ 3 * q))) q x).card : ℝ) *
        step w (fun i => ((i + 1) ^ 3 + m ^ 3 + 1) * q) m K x := by
  have hcube : Monotone fun i : ℕ => i ^ 3 * q := fun i j hij =>
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hij 3)
  have he : Monotone fun i : ℕ => ((i + 1) ^ 3 + m ^ 3 + 1) * q := fun i j hij => by
    have : (i + 1) ^ 3 ≤ (j + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    exact Nat.mul_le_mul_right _ (by omega)
  set θ := step w (fun i => ((i + 1) ^ 3 + m ^ 3 + 1) * q) m K with hθ
  have hθ0 : ∀ x, 0 ≤ θ x := fun x => hw0 _
  rw [sum_win]
  · set box : ℕ → Finset (ℕ × ℕ) := fun i =>
      sec A (m ^ 3 * q) ×ˢ (sec A ((i + 1) ^ 3 * q) \ sec A (i ^ 3 * q)) with hbox
    have hsub : (Ico m (K + 1)).biUnion box ⊆
        sec A (m ^ 3 * q) ×ˢ (sec A ((K + 1) ^ 3 * q) \ sec A (m ^ 3 * q)) := by
      intro p hp
      simp only [hbox, mem_biUnion, mem_Ico, mem_product, mem_sdiff] at hp
      obtain ⟨i, hi, h1, h2, h3⟩ := hp
      rw [mem_product, mem_sdiff]
      exact ⟨h1, sec_mono A (hcube (by omega : i + 1 ≤ K + 1)) h2,
        fun h => h3 (sec_mono A (hcube hi.1) h)⟩
    have hdis : ∀ i j : ℕ, i < j → Disjoint (box i) (box j) := by
      intro i j hij
      rw [disjoint_left]
      intro p hp hp'
      simp only [hbox, mem_product, mem_sdiff] at hp hp'
      exact hp'.2.2 (sec_mono A (hcube hij) hp.2.1)
    have hpd : ((Ico m (K + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint box := by
      intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with h' | h'
      · exact hdis i j h'
      · exact (hdis j i h').symm
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
      fun p _ _ => sum_nonneg fun x _ => hθ0 x)
    rw [sum_biUnion hpd, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have him := (mem_Ico.1 hi).1
    have hs : sec A (i ^ 3 * q) ⊆ sec A ((i + 1) ^ 3 * q) := sec_mono A (hcube i.le_succ)
    have h1 : ∀ p ∈ box i, (q : ℝ) * w i ≤ ∑ x ∈ Ico (p.1 + p.2) (p.1 + p.2 + q), θ x := by
      intro p hp
      simp only [hbox, mem_product, mem_sdiff, mem_sec] at hp
      have h2 : ∑ _x ∈ Ico (p.1 + p.2) (p.1 + p.2 + q), w i ≤
          ∑ x ∈ Ico (p.1 + p.2) (p.1 + p.2 + q), θ x := by
        refine sum_le_sum fun x hx => step_ge hw he him ?_
        have h3 := (mem_Ico.1 hx).2
        have h4 := hp.1.1.2
        have h5 := hp.2.1.1.2
        have h6 : ((i + 1) ^ 3 + m ^ 3 + 1) * q = (i + 1) ^ 3 * q + m ^ 3 * q + q := by ring
        simp only [h6]
        omega
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_cancel_left] at h2
      exact h2
    have h2 := sum_le_sum h1
    rw [sum_const, nsmul_eq_mul, card_product, card_sdiff_of_subset hs, Nat.cast_mul,
      Nat.cast_sub (card_le_card hs)] at h2
    refine le_trans (le_of_eq ?_) h2
    ring
  · intro p hp x hx
    simp only [mem_product, mem_sdiff, mem_sec] at hp
    rw [mem_Ico] at hx ⊢
    have h4 := hp.1.1.2
    have h5 := hp.2.1.1.2
    have h6 : ((K + 1) ^ 3 + m ^ 3 + 1) * q = (K + 1) ^ 3 * q + m ^ 3 * q + q := by ring
    have h7 : m ^ 3 * q < p.2 := by
      by_contra h
      exact hp.2.2 ⟨⟨hp.2.1.1.1, not_lt.1 h⟩, hp.2.1.2⟩
    rw [h6]
    omega

/-- The weights `(m / (i + 1)) ^ 2`. -/
noncomputable def weight (m i : ℕ) : ℝ :=
  ((m : ℝ) / (i + 1)) ^ 2

theorem weight_nonneg (m i : ℕ) : 0 ≤ weight m i := sq_nonneg _

theorem weight_antitone (m : ℕ) : Antitone (weight m) := by
  intro i j hij
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  unfold weight
  gcongr

theorem weight_first (m : ℕ) : weight m m ≤ 1 := by
  refine pow_le_one₀ (by positivity) ?_
  rw [div_le_one (by positivity)]
  linarith

/-- The total weight of the blocks. -/
theorem weight_sum (m : ℕ) : ∀ k : ℕ, m ≤ k →
    (m : ℝ) ^ 2 * (1 / (m + 1) - 1 / (k + 1)) ≤ ∑ i ∈ Ico m k, weight m i := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ico_succ_top hk]
    have h : (m : ℝ) ^ 2 * (1 / (k + 1) - 1 / (k + 2)) ≤ weight m k := by
      have e : weight m k = (m : ℝ) ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := by
        rw [weight, div_pow]
        ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    push_cast
    have e2 : (k : ℝ) + 1 + 1 = k + 2 := by ring
    rw [e2]
    linarith

/-- The total energy of the weights. -/
theorem weight_energy (m : ℕ) : ∀ k : ℕ, m ≤ k →
    ∑ i ∈ Ico m k, (3 * ((i : ℝ) + 2) ^ 2) * weight m (i + 1) ^ 2 ≤
      3 * (m : ℝ) ^ 4 * (1 / (m + 1) - 1 / (k + 1)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ico_succ_top hk]
    have h : (3 * ((k : ℝ) + 2) ^ 2) * weight m (k + 1) ^ 2 ≤
        3 * (m : ℝ) ^ 4 * (1 / (k + 1) - 1 / (k + 2)) := by
      have e : (3 * ((k : ℝ) + 2) ^ 2) * weight m (k + 1) ^ 2 =
          3 * (m : ℝ) ^ 4 * (1 / ((k : ℝ) + 2) ^ 2) := by
        rw [weight]
        push_cast
        have e2 : (k : ℝ) + 1 + 1 = k + 2 := by ring
        rw [e2]
        field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    push_cast
    have e2 : (k : ℝ) + 1 + 1 = k + 2 := by ring
    rw [e2]
    linarith

/-- The energy of the step function built from the weights. -/
theorem far_energy {m K : ℕ} (hmK : m ≤ K) (q : ℕ) :
    ∑ x ∈ Ico (m ^ 3 * q) (((K + 1) ^ 3 + m ^ 3 + 1) * q),
      step (weight m) (fun i => ((i + 1) ^ 3 + m ^ 3 + 1) * q) m K x ^ 2 ≤
    q * (((m : ℝ) + 1) ^ 3 + 1 + 3 * (m : ℝ) ^ 3) := by
  have he : Monotone fun i : ℕ => ((i + 1) ^ 3 + m ^ 3 + 1) * q := fun i j hij => by
    have : (i + 1) ^ 3 ≤ (j + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    exact Nat.mul_le_mul_right _ (by omega)
  have ha : m ^ 3 * q ≤ ((m + 1) ^ 3 + m ^ 3 + 1) * q := Nat.mul_le_mul_right _ (by omega)
  have h := step_energy (weight_antitone m) (weight_nonneg m) he (K := K) ha K hmK le_rfl
  refine h.trans ?_
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : weight m m ^ 2 ≤ 1 := pow_le_one₀ (weight_nonneg m m) (weight_first m)
  have h2 : ∑ i ∈ Ico m K, ((((((i + 1) + 1) ^ 3 + m ^ 3 + 1) * q : ℕ) : ℝ) -
      (((i + 1) ^ 3 + m ^ 3 + 1) * q : ℕ)) * weight m (i + 1) ^ 2 ≤
      q * ∑ i ∈ Ico m K, (3 * ((i : ℝ) + 2) ^ 2) * weight m (i + 1) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have e : (((((i + 1) + 1) ^ 3 + m ^ 3 + 1) * q : ℕ) : ℝ) -
        (((i + 1) ^ 3 + m ^ 3 + 1) * q : ℕ) = q * (3 * (i : ℝ) ^ 2 + 9 * i + 7) := by
      push_cast
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hq
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have h3 := weight_energy m K hmK
  have h4 : 3 * (m : ℝ) ^ 4 * (1 / (m + 1) - 1 / (K + 1)) ≤ 3 * (m : ℝ) ^ 3 := by
    have e1 : (m : ℝ) * (1 / (m + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    have e2 : 0 ≤ (m : ℝ) * (1 / (K + 1)) := by positivity
    have e3 : (m : ℝ) * (1 / (m + 1) - 1 / (K + 1)) ≤ 1 := by
      rw [mul_sub]
      linarith
    calc 3 * (m : ℝ) ^ 4 * (1 / (m + 1) - 1 / (K + 1))
        = 3 * (m : ℝ) ^ 3 * (m * (1 / (m + 1) - 1 / (K + 1))) := by ring
      _ ≤ 3 * (m : ℝ) ^ 3 * 1 := by gcongr
      _ = _ := by ring
  have h5 : (q : ℝ) * ∑ i ∈ Ico m K, (3 * ((i : ℝ) + 2) ^ 2) * weight m (i + 1) ^ 2 ≤
      q * (3 * (m : ℝ) ^ 3) := mul_le_mul_of_nonneg_left (h3.trans h4) hq
  have e6 : (((((m + 1) ^ 3 + m ^ 3 + 1) * q : ℕ) : ℝ) - (m ^ 3 * q : ℕ)) =
      q * (((m : ℝ) + 1) ^ 3 + 1) := by
    push_cast
    ring
  have h6 : (((((m + 1) ^ 3 + m ^ 3 + 1) * q : ℕ) : ℝ) - (m ^ 3 * q : ℕ)) * weight m m ^ 2 ≤
      q * (((m : ℝ) + 1) ^ 3 + 1) := by
    rw [e6]
    exact mul_le_of_le_one_right (by positivity) h1
  calc _ ≤ q * (((m : ℝ) + 1) ^ 3 + 1) + q * (3 * (m : ℝ) ^ 3) := add_le_add h6 (h2.trans h5)
    _ = _ := by ring

/-- The second moment of the far pairs. -/
theorem far_lower {A : Set ℕ} {l b : ℝ} (hl : 0 ≤ l) (hb : 0 ≤ b) {x₀ m K q : ℕ} (hmK : m ≤ K)
    (hq : x₀ ≤ q) (h : ∀ k : ℕ, x₀ ≤ k → l * (k : ℝ) ^ (1 / 3 : ℝ) ≤ (sec A k).card)
    (hup : b ≤ max (l * (q : ℝ) ^ (1 / 3 : ℝ) * ((m : ℝ) ^ 2 * (1 / (m + 1) - 1 / (K + 2))) -
      ((sec A (m ^ 3 * q)).card - l * (q : ℝ) ^ (1 / 3 : ℝ) * m)) 0) :
    (l * (q : ℝ) ^ (1 / 3 : ℝ) * m * q * b) ^ 2 ≤
      (∑ x ∈ Ico (m ^ 3 * q) (((K + 1) ^ 3 + m ^ 3 + 1) * q),
        ((win (sec A (m ^ 3 * q) ×ˢ (sec A ((K + 1) ^ 3 * q) \ sec A (m ^ 3 * q))) q x).card : ℝ)
          ^ 2) * (q * (((m : ℝ) + 1) ^ 3 + 1 + 3 * (m : ℝ) ^ 3)) := by
  set r : ℝ := (q : ℝ) ^ (1 / 3 : ℝ) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg q) _
  have hc : ∀ i : ℕ, l * r * i ≤ (sec A (i ^ 3 * q)).card := count_lower hq h
  have h1 := abel_far (c := fun i => ((sec A (i ^ 3 * q)).card : ℝ)) hc (weight_antitone m)
    (K + 1) (hmK.trans K.le_succ)
  have h2 := weight_sum m (K + 1) (hmK.trans K.le_succ)
  have h3 : 0 ≤ (((sec A ((K + 1) ^ 3 * q)).card : ℝ) - l * r * (K + 1 : ℕ)) * weight m (K + 1) :=
    mul_nonneg (sub_nonneg.2 (hc (K + 1))) (weight_nonneg _ _)
  have h4 : (((sec A (m ^ 3 * q)).card : ℝ) - l * r * m) * weight m m ≤
      (sec A (m ^ 3 * q)).card - l * r * m :=
    mul_le_of_le_one_right (sub_nonneg.2 (hc m)) (weight_first m)
  have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hl hr0)
  push_cast at h5
  have e2 : (K : ℝ) + 1 + 1 = K + 2 := by ring
  rw [e2] at h5
  have hM : b ≤ ∑ i ∈ Ico m (K + 1), weight m i *
      (((sec A ((i + 1) ^ 3 * q)).card : ℝ) - (sec A (i ^ 3 * q)).card) := by
    refine hup.trans (max_le (by linarith) (sum_nonneg fun i _ => ?_))
    refine mul_nonneg (weight_nonneg m i) (sub_nonneg.2 (Nat.cast_le.2 (card_le_card ?_)))
    exact sec_mono A (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left i.le_succ 3))
  have hmass := far_mass A (weight_antitone m) (weight_nonneg m) (m := m) (K := K) (q := q)
  have hlow : l * r * m * q * b ≤ _ := le_trans
    (mul_le_mul (mul_le_mul_of_nonneg_right (hc m) (Nat.cast_nonneg q)) hM hb (by positivity)) hmass
  have hsq := pow_le_pow_left₀ (by positivity) hlow 2
  refine hsq.trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
  exact mul_le_mul_of_nonneg_left (far_energy hmK q) (sum_nonneg fun _ _ => sq_nonneg _)

/-- The second moment of the near pairs. -/
theorem near_lower (A : Set ℕ) (N H : ℕ) : ((pairs A N).card : ℝ) ^ 2 * (H : ℝ) ^ 2 ≤
    (N + H) * ∑ x ∈ range (N + H), ((win (pairs A N) H x).card : ℝ) ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := range (N + H))
    (f := fun x => ((win (pairs A N) H x).card : ℝ))
  have h1 := sum_win (P := pairs A N) (H := H) (X := range (N + H)) (fun p hp x hx => by
    have := (mem_pairs.1 hp).2
    rw [mem_Ico] at hx
    rw [mem_range]
    omega) fun _ => 1
  simp only [mul_one, sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul] at h1
  rw [h1, card_range] at h
  push_cast at h
  rw [← mul_pow]
  exact h

end BThreeLowerLimit
