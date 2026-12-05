import QubitMub.Frames

/-!
# The bilinear family, every dimension

For a permutation `σ` and weights `M_i ∈ [0, 1]` of the cells `(i, σ i)`, with
`g = √2 + (∑ M_i) / 2`, the parent family is
`(1 - M_{σ⁻¹ j}) A_i + (1 - M_i) B_j + g (A_i B_j + B_j A_i) + [j = σ i] M_i 1`. A partial matching
is given by `M_i = 0` at the indices which are not matched.
-/

set_option autoImplicit false

open Matrix Complex ComplexConjugate
open scoped ComplexOrder InnerProductSpace

namespace QubitMub

variable {d : ℕ}

theorem re_dotProduct_self (x : Fin d → ℂ) : (star x ⬝ᵥ x).re = ∑ k, normSq (x k) := by
  simp only [dotProduct, Pi.star_apply, re_sum, normSq_apply, star_def, mul_re, conj_re, conj_im]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Parseval. -/
theorem sum_normSq_coord (a : Bases d) (x : Fin d → ℂ) :
    ∑ i, normSq (coord a x i) = (star x ⬝ᵥ x).re := by
  have h : (star x ⬝ᵥ ((∑ i, measurement a i) *ᵥ x)).re = (star x ⬝ᵥ x).re := by
    rw [sum_measurement, one_mulVec]
  rw [← h, sum_mulVec, dotProduct_sum, re_sum]
  exact Finset.sum_congr rfl fun i _ => (form_measurement a x i).symm

theorem sum_normSq_overlap (a b : Bases d) (i : Fin d) :
    ∑ j, normSq (overlap a b i j) = 1 := by
  have h := congrFun (congrFun (overlap_mul_conjTranspose a b) i) i
  rw [mul_apply, one_apply_eq] at h
  have h2 := congrArg re h
  rw [re_sum, one_re] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply, star_def, mul_conj, ofReal_re]

theorem sum_normSq_overlap' (a b : Bases d) (j : Fin d) :
    ∑ i, normSq (overlap a b i j) = 1 := by
  rw [← sum_normSq_overlap b a j]
  exact Finset.sum_congr rfl fun i _ => by rw [← overlap_conj a b, normSq_conj]

/-- Bessel's inequality for the component of `b_j` orthogonal to `a_i`. -/
theorem bessel (a b : Bases d) (x : Fin d → ℂ) (i j : Fin d) :
    normSq (coord b x j - conj (overlap a b i j) * coord a x i) ≤
      (1 - normSq (overlap a b i j)) * ((star x ⬝ᵥ x).re - normSq (coord a x i)) := by
  have e1 : coord b x j - conj (overlap a b i j) * coord a x i =
      ∑ k ∈ Finset.univ.erase i, conj (overlap a b k j) * coord a x k := by
    rw [coord_change a b x j, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  have e2 : 1 - normSq (overlap a b i j) =
      ∑ k ∈ Finset.univ.erase i, ‖overlap a b k j‖ ^ 2 := by
    rw [← sum_normSq_overlap' a b j, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [normSq_eq_norm_sq]
    ring
  have e3 : (star x ⬝ᵥ x).re - normSq (coord a x i) =
      ∑ k ∈ Finset.univ.erase i, ‖coord a x k‖ ^ 2 := by
    rw [← sum_normSq_coord a x, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [normSq_eq_norm_sq]
    ring
  rw [e1, e2, e3, normSq_eq_norm_sq]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp only [norm_mul, RCLike.norm_conj]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The form of a matched cell. -/
theorem matched_cell {y α β : ℂ} {c M g n : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hy : normSq y = c ^ 2)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (hg : 0 ≤ g) (hM : 0 ≤ (1 - c) * (1 - g * c) + M * c)
    (hn : normSq (β - conj y * α) ≤ (1 - c ^ 2) * (n - normSq α)) (hn0 : 0 ≤ n) :
    0 ≤ (1 - M) * normSq α + (1 - M) * normSq β + 2 * g * (conj α * y * β).re + M * n := by
  have hα := normSq_nonneg α
  have hβ := normSq_nonneg β
  have e : normSq (β - conj y * α) =
      normSq β + c ^ 2 * normSq α - 2 * (conj α * y * β).re := by
    rw [← hy]
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im]
    ring
  have h1 : |(conj α * y * β).re| ≤ ‖α‖ * ‖y‖ * ‖β‖ := by
    refine (abs_re_le_norm _).trans ?_
    simp
  have hyn : ‖y‖ = c := by
    rw [normSq_eq_norm_sq] at hy
    exact (pow_left_inj₀ (norm_nonneg _) hc0 two_ne_zero).1 hy
  rw [hyn] at h1
  obtain ⟨h1', h1''⟩ := abs_le.1 h1
  have hsq := sq_nonneg (‖α‖ - ‖β‖)
  rw [normSq_eq_norm_sq α] at hα hn e ⊢
  rw [normSq_eq_norm_sq β] at hβ e ⊢
  set ρ := (conj α * y * β).re
  rcases hc1.eq_or_lt with rfl | hc
  · have h0 : ρ = ‖α‖ ^ 2 := by
      have hz : normSq (β - conj y * α) = 0 := by
        refine le_antisymm ?_ (normSq_nonneg _)
        linarith
      have hβ2 : β = conj y * α := by
        rw [normSq_eq_zero, sub_eq_zero] at hz
        exact hz
      rw [hz] at e
      have : ‖β‖ = ‖α‖ := by rw [hβ2, norm_mul, RCLike.norm_conj, hyn, one_mul]
      rw [this] at e
      linarith
    rw [h0]
    have : 0 ≤ 1 - M := by linarith
    positivity
  · rw [e] at hn
    have hc2 : 0 < 1 - c ^ 2 := by nlinarith
    have hN : ‖α‖ ^ 2 + ‖β‖ ^ 2 - 2 * ρ ≤ (1 - c ^ 2) * n := by linarith
    have hab : 0 ≤ ‖α‖ * ‖β‖ := by positivity
    -- multiply by `1 - c ^ 2`
    refine nonneg_of_mul_nonneg_right ?_ hc2
    have h2 := mul_le_mul_of_nonneg_left hN hM0
    -- the two eigenvalues
    have l1 : 0 ≤ ((1 - M) * (1 - c ^ 2) + M) - c * (g * (1 - c ^ 2) - M) := by
      have := mul_nonneg hM (show 0 ≤ 1 + c by linarith)
      nlinarith
    have l2 : 0 ≤ ((1 - M) * (1 - c ^ 2) + M) + c * (g * (1 - c ^ 2) - M) := by
      have e2 : ((1 - M) * (1 - c ^ 2) + M) + c * (g * (1 - c ^ 2) - M) =
        (1 - c) * ((1 - M) * (1 + c) + M + c * (g * (1 + c))) := by ring
      rw [e2]
      have : 0 ≤ 1 - M := by linarith
      have : 0 ≤ 1 - c := by linarith
      positivity
    have key : 0 ≤ ((1 - M) * (1 - c ^ 2) + M) * (‖α‖ ^ 2 + ‖β‖ ^ 2) +
        2 * (g * (1 - c ^ 2) - M) * ρ := by
      rcases le_total 0 (g * (1 - c ^ 2) - M) with hk | hk
      · have h3 := mul_le_mul_of_nonneg_left h1' hk
        have h4 := mul_nonneg l1 hab
        have hD : 0 ≤ (1 - M) * (1 - c ^ 2) + M := by nlinarith
        have h5 := mul_nonneg hD hsq
        linarith
      · have h3 := mul_le_mul_of_nonneg_left h1'' (neg_nonneg.2 hk)
        have h4 := mul_nonneg l2 hab
        have hD : 0 ≤ (1 - M) * (1 - c ^ 2) + M := by nlinarith
        have h5 := mul_nonneg hD hsq
        linarith
    linarith

/-- The bilinear correction. -/
noncomputable def bilinear (a b : Bases d) (σ : Equiv.Perm (Fin d)) (M : Fin d → ℝ)
    (i j : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  (((∑ k, M k) / 2 : ℝ) : ℂ) •
      (measurement a i * measurement b j + measurement b j * measurement a i) -
    ((M (σ.symm j) : ℝ) : ℂ) • measurement a i - ((M i : ℝ) : ℂ) • measurement b j +
    (((if j = σ i then M i else 0 : ℝ)) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)

theorem isHermitian_bilinear (a b : Bases d) (σ : Equiv.Perm (Fin d)) (M : Fin d → ℝ)
    (i j : Fin d) : (bilinear a b σ M i j).IsHermitian := by
  have h1 := isHermitian_measurement a i
  have h2 := isHermitian_measurement b j
  rw [IsHermitian, bilinear]
  simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, h1.eq,
    h2.eq, star_def, conj_ofReal, conjTranspose_one]
  rw [add_comm (measurement b j * measurement a i)]

theorem sum_bilinear_right (a b : Bases d) (σ : Equiv.Perm (Fin d)) (M : Fin d → ℝ) (i : Fin d) :
    ∑ j, bilinear a b σ M i j = 0 := by
  have hs : ∑ j, ((M (σ.symm j) : ℝ) : ℂ) = ((∑ k, M k : ℝ) : ℂ) := by
    rw [Equiv.sum_comp σ.symm fun k => ((M k : ℝ) : ℂ), ofReal_sum]
  simp only [bilinear, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
    ← Finset.mul_sum, ← Finset.sum_mul, sum_measurement, mul_one, one_mul, ← Finset.sum_smul, hs,
    ← ofReal_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  push_cast
  module

theorem sum_bilinear_left (a b : Bases d) (σ : Equiv.Perm (Fin d)) (M : Fin d → ℝ) (j : Fin d) :
    ∑ i, bilinear a b σ M i j = 0 := by
  have hs : ∑ i, (if j = σ i then M i else 0) = M (σ.symm j) := by
    rw [Finset.sum_eq_single (σ.symm j)]
    · simp
    · intro k _ hk
      rw [if_neg]
      rintro rfl
      simp at hk
    · simp
  simp only [bilinear, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
    ← Finset.mul_sum, ← Finset.sum_mul, sum_measurement, mul_one, one_mul, ← Finset.sum_smul,
    ← ofReal_sum, hs]
  push_cast
  module

theorem form_bilinear (a b : Bases d) (σ : Equiv.Perm (Fin d)) (M : Fin d → ℝ) (i j : Fin d)
    (x : Fin d → ℂ) :
    (star x ⬝ᵥ (bilinear a b σ M i j *ᵥ x)).re =
      (∑ k, M k) * (conj (coord a x i) * overlap a b i j * coord b x j).re -
      M (σ.symm j) * normSq (coord a x i) - M i * normSq (coord b x j) +
      (if j = σ i then M i else 0) * (star x ⬝ᵥ x).re := by
  rw [bilinear, add_mulVec, sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, smul_mulVec,
    smul_mulVec, add_mulVec, one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_add, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, add_re, sub_re, sub_re, re_ofReal_mul, re_ofReal_mul,
    re_ofReal_mul, re_ofReal_mul, add_re, form_measurement, form_measurement, form_mul a b x i j,
    form_mul' a b x i j]
  ring

/-- The bilinear family, every dimension: a partial matching of cells with weights `M` and
`g = √2 + (∑ M) / 2` gives joint measurability at `qMUBValue d` as soon as every matched cell
satisfies `(1 - c) (1 - g c) + M c ≥ 0`, `c` its overlap, and every other cell satisfies
`g^2 |u_ij|^2 ≤ (1 - M_i) (1 - M_j)`. -/
theorem jointlyMeasurable_of_matching (hd : 0 < d) (a b : Bases d) (σ : Equiv.Perm (Fin d))
    (M : Fin d → ℝ) (g : ℝ) (hg : g = √2 + (∑ k, M k) / 2) (hM0 : ∀ i, 0 ≤ M i)
    (hM1 : ∀ i, M i ≤ 1)
    (hdiag : ∀ i, 0 ≤ (1 - ‖overlap a b i (σ i)‖) * (1 - g * ‖overlap a b i (σ i)‖) +
      M i * ‖overlap a b i (σ i)‖)
    (hoff : ∀ i j, j ≠ σ i →
      g ^ 2 * normSq (overlap a b i j) ≤ (1 - M i) * (1 - M (σ.symm j))) :
    JointlyMeasurable (depolarise (qMUBValue d) (measurement a))
      (depolarise (qMUBValue d) (measurement b)) := by
  have hg0 : 0 ≤ g := by
    rw [hg]
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hM0 k
    positivity
  refine jointlyMeasurable_of_correction hd a b (bilinear a b σ M) (isHermitian_bilinear a b σ M)
    (sum_bilinear_right a b σ M) (sum_bilinear_left a b σ M) fun i j x => ?_
  rw [form_bilinear]
  by_cases h : j = σ i
  · subst h
    have hn1 : ‖overlap a b i (σ i)‖ ≤ 1 := by
      have h1 := Finset.single_le_sum (f := fun j => normSq (overlap a b i j))
        (fun j _ => normSq_nonneg _) (Finset.mem_univ (σ i))
      rw [sum_normSq_overlap, normSq_eq_norm_sq] at h1
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1
    have hb := bessel a b x i (σ i)
    rw [normSq_eq_norm_sq (overlap a b i (σ i))] at hb
    have key := matched_cell (norm_nonneg _) hn1 (normSq_eq_norm_sq _) (hM0 i) (hM1 i) hg0
      (hdiag i) hb (by rw [re_dotProduct_self]; exact Finset.sum_nonneg fun k _ => normSq_nonneg _)
    rw [hg] at key
    rw [if_pos rfl, Equiv.symm_apply_apply]
    linarith
  · have hκ : normSq ((g : ℂ) * overlap a b i j) ≤ (1 - M (σ.symm j)) * (1 - M i) := by
      rw [normSq_mul, normSq_ofReal, ← pow_two, mul_comm (1 - M (σ.symm j))]
      exact hoff i j h
    have key := form_nonneg (sub_nonneg.2 (hM1 _)) (sub_nonneg.2 (hM1 _)) hκ (coord a x i)
      (coord b x j)
    have e : (conj (coord a x i) * ((g : ℂ) * overlap a b i j) * coord b x j).re =
        g * (conj (coord a x i) * overlap a b i j * coord b x j).re := by
      rw [← re_ofReal_mul]; congr 1; ring
    rw [e, hg] at key
    rw [if_neg h]
    linarith

end QubitMub
