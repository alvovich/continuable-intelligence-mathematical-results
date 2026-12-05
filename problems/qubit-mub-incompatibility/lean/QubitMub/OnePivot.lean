import QubitMub.Bilinear

/-!
# The bilinear family with given pivots and with one pivot, every dimension
-/

set_option autoImplicit false

open Matrix Complex ComplexConjugate
open scoped ComplexOrder InnerProductSpace

namespace QubitMub

variable {d : ℕ}

theorem norm_overlap_le_one (a b : Bases d) (i j : Fin d) : ‖overlap a b i j‖ ≤ 1 := by
  have h1 := Finset.single_le_sum (f := fun j => normSq (overlap a b i j))
    (fun j _ => normSq_nonneg _) (Finset.mem_univ j)
  rw [sum_normSq_overlap, normSq_eq_norm_sq] at h1
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1

theorem normSq_add_le_row (a b : Bases d) (i : Fin d) {j j' : Fin d} (h : j ≠ j') :
    normSq (overlap a b i j) + normSq (overlap a b i j') ≤ 1 := by
  rw [← sum_normSq_overlap a b i, ← Finset.sum_pair (f := fun k => normSq (overlap a b i k)) h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => normSq_nonneg _

theorem normSq_add_le_col (a b : Bases d) (j : Fin d) {i i' : Fin d} (h : i ≠ i') :
    normSq (overlap a b i j) + normSq (overlap a b i' j) ≤ 1 := by
  rw [← sum_normSq_overlap' a b j, ← Finset.sum_pair (f := fun k => normSq (overlap a b k j)) h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => normSq_nonneg _

/-- The bilinear family with the pivots `(p, σ p)`, `p ∈ S`, and the weights
`M_p = (1 - c_p) (g - 1 / c_p)`. -/
theorem jointlyMeasurable_of_pivots (hd : 0 < d) (a b : Bases d) (σ : Equiv.Perm (Fin d))
    (S : Finset (Fin d)) (c M : Fin d → ℝ) (g : ℝ) (hc : ∀ i, c i = ‖overlap a b i (σ i)‖)
    (hc0 : ∀ i ∈ S, 0 < c i)
    (hg : g * (1 - (∑ i ∈ S, (1 - c i)) / 2) = √2 - (∑ i ∈ S, (1 / c i - 1)) / 2)
    (hM : ∀ i, M i = if i ∈ S then (1 - c i) * (g - 1 / c i) else 0)
    (hgc : ∀ i ∈ S, 1 ≤ g * c i) (hM1 : ∀ i ∈ S, (1 - c i) * (g - 1 / c i) ≤ 1)
    (hoff : ∀ i j, ¬(j = σ i ∧ i ∈ S) →
      g ^ 2 * normSq (overlap a b i j) ≤ (1 - M i) * (1 - M (σ.symm j))) :
    JointlyMeasurable (depolarise (qMUBValue d) (measurement a))
      (depolarise (qMUBValue d) (measurement b)) := by
  have hle : ∀ i, c i ≤ 1 := fun i => (hc i).trans_le (norm_overlap_le_one a b i (σ i))
  have hM0 : ∀ i, 0 ≤ M i := by
    intro i
    rw [hM]
    split_ifs with h
    · refine mul_nonneg (by linarith [hle i]) ?_
      rw [sub_nonneg, div_le_iff₀ (hc0 i h)]
      exact hgc i h
    · exact le_rfl
  have hM1' : ∀ i, M i ≤ 1 := by
    intro i
    rw [hM]
    split_ifs with h
    · exact hM1 i h
    · exact zero_le_one
  have hsum : ∑ i, M i = g * ∑ i ∈ S, (1 - c i) - ∑ i ∈ S, (1 / c i - 1) := by
    simp only [hM]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := (hc0 i hi).ne'
    field_simp
  have hg' : g = √2 + (∑ k, M k) / 2 := by rw [hsum]; linarith
  refine jointlyMeasurable_of_matching hd a b σ M g hg' hM0 hM1' ?_
    fun i j h => hoff i j fun h' => h h'.1
  intro i
  rw [← hc]
  by_cases h : i ∈ S
  · have := (hc0 i h).ne'
    rw [hM, if_pos h]
    apply le_of_eq
    field_simp
    ring
  · have h1 := hoff i (σ i) fun h' => h h'.2
    have hm : M i = 0 := by rw [hM, if_neg h]
    rw [Equiv.symm_apply_apply, hm, normSq_eq_norm_sq, ← hc] at h1
    have hgc1 : g * c i ≤ 1 := by
      refine (sq_le_one_iff_abs_le_one _).1 ?_ |> fun h => (abs_le.1 h).2
      rw [mul_pow]
      linarith
    rw [hm, zero_mul, add_zero]
    exact mul_nonneg (by linarith [hle i]) (by linarith)

/-- The row and the column of a single pivot: `g^2 (1 - k^2) ≤ 1 - M`, cleared of denominators. -/
theorem one_pivot_row {k : ℝ} (hk : 1 / 2 ≤ k ^ 2) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    ((2 * √2 + 1) * k - 1) ^ 2 * (1 - k) ≤
      k * (k * (k + 1) - 2 * (1 - k) * (√2 * k - 1)) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs1 : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have hv : 1 ≤ √2 * k := by
    rw [← Real.sqrt_sq hk0, ← Real.sqrt_mul (by norm_num), Real.one_le_sqrt]
    linarith
  generalize √2 = s at *
  have h2 : 0 ≤ (6 + 5 * s) * k ^ 2 - (5 + 3 * s) * k + 1 := by
    -- `= ((6 + 5 s) k - (5 + 3 s) + (6 + 5 s) s / 2) (k - s / 2) + ...`
    have hk2 : 0 ≤ k - s / 2 := by nlinarith
    nlinarith [mul_nonneg hk2 hk2, mul_nonneg hk2 hk0,
      mul_nonneg (mul_nonneg hk2 hk2) (by linarith : 0 ≤ s)]
  have e : k * (k * (k + 1) - 2 * (1 - k) * (s * k - 1)) - ((2 * s + 1) * k - 1) ^ 2 * (1 - k) =
      (s * k - 1) * ((6 + 5 * s) * k ^ 2 - (5 + 3 * s) * k + 1) +
        (2 - s * s) * (k ^ 3 + k ^ 2) := by ring
  rw [hs, sub_self, zero_mul, add_zero] at e
  have := mul_nonneg (sub_nonneg.2 hv) h2
  linarith

/-- The bilinear family with one pivot: an overlap `k ≥ 1 / √2` at `(i₀, j₀)`, and overlaps at most
`k (k + 1) / ((2 √2 + 1) k - 1)` outside the row `i₀` and the column `j₀`; every dimension. -/
theorem jointlyMeasurable_of_onePivot (hd : 0 < d) (a b : Bases d) (i₀ j₀ : Fin d)
    (hk : 1 / 2 ≤ normSq (overlap a b i₀ j₀))
    (h : ∀ i j, i ≠ i₀ → j ≠ j₀ →
      ((2 * √2 + 1) * ‖overlap a b i₀ j₀‖ - 1) * ‖overlap a b i j‖ ≤
        ‖overlap a b i₀ j₀‖ * (‖overlap a b i₀ j₀‖ + 1)) :
    JointlyMeasurable (depolarise (qMUBValue d) (measurement a))
      (depolarise (qMUBValue d) (measurement b)) := by
  obtain ⟨k, hkd⟩ : ∃ k, k = ‖overlap a b i₀ j₀‖ := ⟨_, rfl⟩
  have hk1 : k ≤ 1 := hkd.trans_le (norm_overlap_le_one a b i₀ j₀)
  have hk0 : 0 ≤ k := hkd ▸ norm_nonneg _
  rw [normSq_eq_norm_sq, ← hkd] at hk
  rw [← hkd] at h
  have hkp : 0 < k := by nlinarith
  have hs1 : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have hv : 1 ≤ √2 * k := by
    rw [← Real.sqrt_sq hk0, ← Real.sqrt_mul (by norm_num), Real.one_le_sqrt]
    linarith
  have hsub : ∀ i j, i = i₀ ∨ j = j₀ → ¬(i = i₀ ∧ j = j₀) →
      normSq (overlap a b i j) ≤ 1 - k ^ 2 := by
    intro i j hij hn
    rw [hkd, ← normSq_eq_norm_sq]
    rcases hij with rfl | rfl
    · linarith [normSq_add_le_row a b i (j := j) (j' := j₀) fun e => hn ⟨rfl, e⟩]
    · linarith [normSq_add_le_col a b j (i := i) (i' := i₀) fun e => hn ⟨e, rfl⟩]
  set g := ((2 * √2 + 1) * k - 1) / (k * (k + 1)) with hg
  set m := 2 * (1 - k) * (√2 * k - 1) / (k * (k + 1)) with hm
  have hden : 0 < k * (k + 1) := by positivity
  have hg0 : 0 ≤ g := div_nonneg (by linarith) hden.le
  have hm0 : 0 ≤ m := div_nonneg (mul_nonneg (by linarith) (by linarith)) hden.le
  have hgm : g = √2 + m / 2 := by rw [hg, hm]; field_simp; ring
  have hrow : g ^ 2 * (1 - k ^ 2) ≤ 1 - m := by
    have e1 : 1 - m = (k * (k * (k + 1) - 2 * (1 - k) * (√2 * k - 1))) / (k ^ 2 * (k + 1)) := by
      rw [hm]; field_simp
    have e2 : g ^ 2 * (1 - k ^ 2) =
        (((2 * √2 + 1) * k - 1) ^ 2 * (1 - k)) / (k ^ 2 * (k + 1)) := by
      rw [hg]; field_simp; ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (one_pivot_row hk hk0 hk1) (by positivity)
  have hm1 : m ≤ 1 := by
    have : 0 ≤ g ^ 2 * (1 - k ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith)
    linarith
  have hrest : ∀ i j, i ≠ i₀ → j ≠ j₀ → g * ‖overlap a b i j‖ ≤ 1 := by
    intro i j hi hj
    rw [hg, div_mul_eq_mul_div, div_le_one hden]
    exact h i j hi hj
  have hrest2 : ∀ i j, i ≠ i₀ → j ≠ j₀ → g ^ 2 * normSq (overlap a b i j) ≤ 1 := by
    intro i j hi hj
    rw [normSq_eq_norm_sq, ← mul_pow]
    exact pow_le_one₀ (mul_nonneg hg0 (norm_nonneg _)) (hrest i j hi hj)
  have hσ0 : Equiv.swap i₀ j₀ i₀ = j₀ := Equiv.swap_apply_left _ _
  have hσ : ∀ i, i ≠ i₀ → Equiv.swap i₀ j₀ i ≠ j₀ := by
    intro i hi e
    exact hi ((Equiv.swap i₀ j₀).injective (e.trans hσ0.symm))
  refine jointlyMeasurable_of_matching hd a b (Equiv.swap i₀ j₀) (Pi.single i₀ m) g ?_ ?_ ?_ ?_ ?_
  · rw [Finset.sum_pi_single', if_pos (Finset.mem_univ _)]
    exact hgm
  · intro i
    rcases eq_or_ne i i₀ with rfl | hi
    · simpa using hm0
    · simp [hi]
  · intro i
    rcases eq_or_ne i i₀ with rfl | hi
    · simpa using hm1
    · simp [hi]
  · intro i
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [hσ0, ← hkd, Pi.single_eq_same]
      apply le_of_eq
      rw [hg, hm]
      field_simp
      ring
    · rw [Pi.single_eq_of_ne hi, zero_mul, add_zero]
      exact mul_nonneg (by linarith [norm_overlap_le_one a b i (Equiv.swap i₀ j₀ i)])
        (by linarith [hrest i _ hi (hσ i hi)])
  · intro i j hj
    have hj' : Equiv.swap i₀ j₀ j = i₀ ↔ j = j₀ := by
      rw [Equiv.swap_apply_eq_iff, hσ0]
    rw [Equiv.symm_swap]
    rcases eq_or_ne i i₀ with rfl | hi
    · have hjj : j ≠ j₀ := fun e => hj (by rw [hσ0, e])
      rw [Pi.single_eq_same, Pi.single_eq_of_ne fun e => hjj (hj'.1 e), sub_zero, mul_one]
      exact (mul_le_mul_of_nonneg_left (hsub i j (Or.inl rfl) fun e => hjj e.2)
        (sq_nonneg g)).trans hrow
    · rw [Pi.single_eq_of_ne hi, sub_zero, one_mul]
      rcases eq_or_ne j j₀ with rfl | hjj
      · rw [hj'.2 rfl, Pi.single_eq_same]
        exact (mul_le_mul_of_nonneg_left (hsub i j (Or.inr rfl) fun e => hi e.1)
          (sq_nonneg g)).trans hrow
      · rw [Pi.single_eq_of_ne fun e => hjj (hj'.1 e), sub_zero]
        exact hrest2 i j hi hjj

/-- One arbitrary overlap, all the others at most `697 / 1000`; every dimension. -/
theorem jointlyMeasurable_of_oneLarge (hd : 0 < d) (a b : Bases d) (i₀ j₀ : Fin d)
    (h : ∀ i j, ¬(i = i₀ ∧ j = j₀) → ‖⟪a i, b j⟫_ℂ‖ ≤ 697 / 1000) :
    JointlyMeasurable (depolarise (qMUBValue d) (measurement a))
      (depolarise (qMUBValue d) (measurement b)) := by
  rcases le_total (1 / 2) (normSq (overlap a b i₀ j₀)) with hk | hk
  · refine jointlyMeasurable_of_onePivot hd a b i₀ j₀ hk fun i j hi _ => ?_
    have h1 := h i j fun e => hi e.1
    rw [← overlap_eq_inner] at h1
    rw [normSq_eq_norm_sq] at hk
    have hk0 := norm_nonneg (overlap a b i₀ j₀)
    generalize ‖overlap a b i₀ j₀‖ = k at *
    have hs : √2 ≤ 14143 / 10000 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hs0 : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
    have hk2 : 1 / 2 ≤ k := by nlinarith
    have h3 : (2 * √2 + 1) * k - 1 ≤ (2 * (14143 / 10000) + 1) * k - 1 := by nlinarith
    have h4 : 0 ≤ (2 * √2 + 1) * k - 1 := by nlinarith
    calc ((2 * √2 + 1) * k - 1) * ‖overlap a b i j‖
        ≤ ((2 * (14143 / 10000) + 1) * k - 1) * (697 / 1000) :=
          mul_le_mul h3 h1 (norm_nonneg _) (h4.trans h3)
      _ ≤ k * (k + 1) := by nlinarith [sq_nonneg (k - 835 / 1000)]
  · refine jointlyMeasurable_of_small hd a b fun i j => ?_
    by_cases hij : i = i₀ ∧ j = j₀
    · rw [hij.1, hij.2]; exact hk
    · have h1 := h i j hij
      rw [← overlap_eq_inner] at h1
      rw [normSq_eq_norm_sq]
      nlinarith [norm_nonneg (overlap a b i j)]

end QubitMub
