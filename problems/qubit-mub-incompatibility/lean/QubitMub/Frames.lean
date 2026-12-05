import QubitMub.Statement
import QubitMub.Cells

/-!
# From cells to joint measurability

A family of Hermitian matrices with zero marginals which makes all cells of
`A_i + B_j + √2 (A_i B_j + B_j A_i)` positive semidefinite gives joint measurability.
-/

set_option autoImplicit false

open Matrix Complex ComplexConjugate
open scoped ComplexOrder InnerProductSpace

namespace QubitMub

variable {d : ℕ}

/-- The overlap `⟨a_i, b_j⟩`. -/
noncomputable def overlap (a b : Bases d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => star (a i).ofLp ⬝ᵥ (b j).ofLp

theorem overlap_eq_inner (a b : Bases d) (i j : Fin d) : overlap a b i j = ⟪a i, b j⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- The coordinate `⟨a_i, x⟩`. -/
noncomputable def coord (a : Bases d) (x : Fin d → ℂ) (i : Fin d) : ℂ := star (a i).ofLp ⬝ᵥ x

theorem measurement_mulVec (a : Bases d) (x : Fin d → ℂ) (i : Fin d) :
    measurement a i *ᵥ x = coord a x i • (a i).ofLp := by
  ext k
  simp only [measurement, mulVec, dotProduct, vecMulVec_apply, coord, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sum_coord (a : Bases d) (x : Fin d → ℂ) : ∑ i, coord a x i • (a i).ofLp = x := by
  have h := congrArg WithLp.ofLp (a.sum_repr' (WithLp.toLp 2 x))
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at h
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h
  rw [coord, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- Completeness. -/
theorem sum_measurement (a : Bases d) : ∑ i, measurement a i = 1 := by
  refine ext_of_mulVec_single fun k => ?_
  rw [sum_mulVec, one_mulVec]
  simp_rw [measurement_mulVec]
  exact sum_coord a _

theorem coord_basis (a b : Bases d) (i j : Fin d) : coord a (b j).ofLp i = overlap a b i j := rfl

theorem coord_self (a : Bases d) (i j : Fin d) :
    coord a (a j).ofLp i = if i = j then 1 else 0 := by
  rw [coord_basis, overlap_eq_inner]
  exact orthonormal_iff_ite.1 a.orthonormal i j

theorem overlap_conj (a b : Bases d) (i j : Fin d) : conj (overlap a b i j) = overlap b a j i := by
  rw [overlap_eq_inner, overlap_eq_inner, inner_conj_symm]

/-- Change of coordinates. -/
theorem coord_change (a b : Bases d) (x : Fin d → ℂ) (j : Fin d) :
    coord b x j = ∑ i, conj (overlap a b i j) * coord a x i := by
  conv_lhs => rw [coord, ← sum_coord a x, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul, smul_eq_mul, mul_comm, overlap_conj]
  rfl

theorem overlap_mul_conjTranspose (a b : Bases d) :
    overlap a b * (overlap a b)ᴴ = 1 := by
  ext i k
  have h := coord_change b a (a k).ofLp i
  rw [coord_self] at h
  rw [mul_apply, one_apply, h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply, coord_basis, ← overlap_conj a b k j, overlap_conj b a j i]
  rfl

theorem trace_measurement (a : Bases d) (i : Fin d) : (measurement a i).trace = 1 := by
  rw [measurement, trace_vecMulVec, dotProduct_comm]
  simpa [coord] using coord_self a i i

theorem isHermitian_measurement (a : Bases d) (i : Fin d) : (measurement a i).IsHermitian := by
  rw [IsHermitian, measurement, conjTranspose_vecMulVec, star_star]

theorem posSemidef_measurement (a : Bases d) (i : Fin d) : (measurement a i).PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem depolarise_measurement (η : ℝ) (a : Bases d) (i : Fin d) :
    depolarise η (measurement a) i =
      (η : ℂ) • measurement a i + (((1 - η) / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [depolarise, trace_measurement]
  push_cast
  rw [mul_one]

theorem form_measurement (a : Bases d) (x : Fin d → ℂ) (i : Fin d) :
    (star x ⬝ᵥ (measurement a i *ᵥ x)).re = normSq (coord a x i) := by
  rw [measurement_mulVec, dotProduct_smul, smul_eq_mul,
    show star x ⬝ᵥ (a i).ofLp = conj (coord a x i) by
      rw [coord, starRingEnd_apply, ← star_dotProduct_star, star_star, dotProduct_comm],
    mul_conj, ofReal_re]

theorem form_mul (a b : Bases d) (x : Fin d → ℂ) (i j : Fin d) :
    star x ⬝ᵥ ((measurement a i * measurement b j) *ᵥ x) =
      conj (coord a x i) * overlap a b i j * coord b x j := by
  rw [← mulVec_mulVec, measurement_mulVec b, mulVec_smul, measurement_mulVec, dotProduct_smul,
    dotProduct_smul, coord_basis,
    show star x ⬝ᵥ (a i).ofLp = conj (coord a x i) by
      rw [coord, starRingEnd_apply, ← star_dotProduct_star, star_star, dotProduct_comm]]
  simp only [smul_eq_mul]
  ring

theorem form_mul' (a b : Bases d) (x : Fin d → ℂ) (i j : Fin d) :
    (star x ⬝ᵥ ((measurement b j * measurement a i) *ᵥ x)).re =
      (conj (coord a x i) * overlap a b i j * coord b x j).re := by
  rw [form_mul, ← conj_re]
  simp only [map_mul, conj_conj, overlap_conj]
  congr 1
  ring

/-- The uncorrected cell `A_i + B_j + √2 (A_i B_j + B_j A_i)`. -/
noncomputable def cell (a b : Bases d) (i j : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  measurement a i + measurement b j +
    ((√2 : ℝ) : ℂ) • (measurement a i * measurement b j + measurement b j * measurement a i)

theorem isHermitian_cell (a b : Bases d) (i j : Fin d) : (cell a b i j).IsHermitian := by
  have h1 := isHermitian_measurement a i
  have h2 := isHermitian_measurement b j
  rw [IsHermitian, cell, conjTranspose_add, conjTranspose_add, conjTranspose_smul,
    conjTranspose_add, conjTranspose_mul, conjTranspose_mul, h1.eq, h2.eq, star_def, conj_ofReal,
    add_comm (measurement b j * measurement a i)]

theorem form_cell (a b : Bases d) (x : Fin d → ℂ) (i j : Fin d) :
    (star x ⬝ᵥ (cell a b i j *ᵥ x)).re =
      normSq (coord a x i) + normSq (coord b x j) +
        2 * √2 * (conj (coord a x i) * overlap a b i j * coord b x j).re := by
  rw [cell, add_mulVec, add_mulVec, smul_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
    dotProduct_smul, dotProduct_add, add_re, add_re, form_measurement, form_measurement,
    smul_eq_mul, re_ofReal_mul, add_re, form_mul a b x i j, form_mul' a b x i j]
  ring

theorem sum_cell_right (a b : Bases d) (i : Fin d) :
    ∑ j, cell a b i j = ((d + 2 * √2 : ℝ) : ℂ) • measurement a i + 1 := by
  simp only [cell, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_measurement, mul_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  module

theorem sum_cell_left (a b : Bases d) (j : Fin d) :
    ∑ i, cell a b i j = ((d + 2 * √2 : ℝ) : ℂ) • measurement b j + 1 := by
  simp only [cell, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_measurement, mul_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  module

theorem scale_mul (hd : 0 < d) :
    (1 / (2 * d + 2 * √2)) * (d + 2 * √2) = qMUBValue d := by
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : 0 < √2 := by positivity
  rw [qMUBValue]
  field_simp
  ring

theorem scale_one (hd : 0 < d) : 1 / (2 * d + 2 * √2) = (1 - qMUBValue d) / d := by
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : 0 < √2 := by positivity
  rw [qMUBValue]
  field_simp
  ring

/-- Correction of the cells by a family with zero marginals. -/
theorem jointlyMeasurable_of_correction (hd : 0 < d) (a b : Bases d)
    (N : Fin d → Fin d → Matrix (Fin d) (Fin d) ℂ) (hN : ∀ i j, (N i j).IsHermitian)
    (hr : ∀ i, ∑ j, N i j = 0) (hc : ∀ j, ∑ i, N i j = 0)
    (hpos : ∀ i j x, 0 ≤ normSq (coord a x i) + normSq (coord b x j) +
        2 * √2 * (conj (coord a x i) * overlap a b i j * coord b x j).re +
        (star x ⬝ᵥ (N i j *ᵥ x)).re) :
    JointlyMeasurable (depolarise (qMUBValue d) (measurement a))
      (depolarise (qMUBValue d) (measurement b)) := by
  have h0 : (0 : ℝ) ≤ 1 / (2 * d + 2 * √2) := by positivity
  have hs : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      ((1 / (2 * d + 2 * √2) : ℝ) : ℂ) • (((d + 2 * √2 : ℝ) : ℂ) • M + 1) =
        (qMUBValue d : ℂ) • M + (((1 - qMUBValue d) / d : ℝ) : ℂ) • 1 := by
    intro M
    rw [smul_add, smul_smul, ← ofReal_mul, scale_mul hd, scale_one hd]
  refine ⟨fun i j => ((1 / (2 * d + 2 * √2) : ℝ) : ℂ) • (cell a b i j + N i j), ?_, ?_, ?_⟩
  · intro i j
    have hH : (cell a b i j + N i j).IsHermitian := (isHermitian_cell a b i j).add (hN i j)
    refine PosSemidef.smul (PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_)
      (by exact_mod_cast h0)
    rw [Complex.nonneg_iff]
    refine ⟨?_, (hH.im_star_dotProduct_mulVec_self x).symm⟩
    rw [add_mulVec, dotProduct_add, add_re, form_cell]
    exact hpos i j x
  · intro i
    rw [← Finset.smul_sum, Finset.sum_add_distrib, hr, add_zero, sum_cell_right, hs,
      depolarise_measurement]
  · intro j
    rw [← Finset.smul_sum, Finset.sum_add_distrib, hc, add_zero, sum_cell_left, hs,
      depolarise_measurement]

/-- A cell with a small overlap needs no correction. -/
theorem small_cell {y : ℂ} (hy : normSq y ≤ 1 / 2) (α β : ℂ) :
    0 ≤ normSq α + normSq β + 2 * √2 * (conj α * y * β).re := by
  have h := cell_form (y := y) (m₁ := 0) (x₁ := 0) (m₂ := 0) (x₂ := 0) (w₁ := 0) (w₂ := 0)
    le_rfl le_rfl (by simp) (by simp) (by simp only [zero_mul, add_zero]; linarith) α β
  simpa using h

theorem normSq_overlap_le {a b : Bases d} {i j : Fin d} (h : ¬1 / √2 < ‖⟪a i, b j⟫_ℂ‖) :
    normSq (overlap a b i j) ≤ 1 / 2 := by
  rw [overlap_eq_inner, normSq_eq_norm_sq]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 h) 2
  rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1

theorem le_normSq_overlap {a b : Bases d} {i j : Fin d} (h : 1 / √2 < ‖⟪a i, b j⟫_ℂ‖) :
    1 / 2 < normSq (overlap a b i j) := by
  rw [overlap_eq_inner, normSq_eq_norm_sq]
  have h1 := pow_lt_pow_left₀ h (by positivity) two_ne_zero
  rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1

/-- Pairs without large overlaps, every dimension (in the source: (C12)). -/
theorem jointlyMeasurable_of_small (hd : 0 < d) (a b : Bases d)
    (h : ∀ i j, normSq (overlap a b i j) ≤ 1 / 2) :
    JointlyMeasurable (depolarise (qMUBValue d) (measurement a))
      (depolarise (qMUBValue d) (measurement b)) := by
  refine jointlyMeasurable_of_correction hd a b (fun _ _ => 0) (fun _ _ => isHermitian_zero)
    (by simp) (by simp) fun i j x => ?_
  rw [zero_mulVec, dotProduct_zero, zero_re, add_zero]
  exact small_cell (h i j) _ _

end QubitMub
