import WordHankelGap.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The singular numbers of the example

On the plane spanned by the empty-word vector and the normalized antisymmetric
two-letter vector, the example acts by the symmetric block with rows `(1, √2)` and
`(√2, 0)`, whose eigenvalues are `2` and `-1`. The symmetric two-letter vector is in
the kernel, and the operator rotates the one-letter plane. Hence the operator has the
singular value decomposition with singular numbers `2, 1, 1, 1`.
-/

namespace WordHankelGap

open private unit unit_apply hankel_apply from WordHankelGap.Basic

private instance : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

private theorem basis_apply' (u v : Word) :
    basis v u = if u = v then 1 else 0 := by
  simp [basis, lp.single_apply, Pi.single_apply]

/-- Pairing with a basis vector reads off a coordinate. -/
theorem inner_basis (w : Word) (x : Fock) : ⟪basis w, x⟫ = x w := by
  simp [basis, lp.inner_single_left]

/-- The normalized antisymmetric two-letter vector `(e_ab - e_ba) / √2`. -/
noncomputable def antisymmetric : Fock :=
  (Real.sqrt 2)⁻¹ • (basis [false, true] - basis [true, false])

private theorem sqrt_two_mul_self : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)

private theorem sqrt_two_ne : Real.sqrt 2 ≠ 0 := by positivity

/-- The empty-word vector goes to `e_ε + √2 · (e_ab - e_ba)/√2`: the first column of the
block. -/
theorem hankel_basis_nil :
    hankel (basis []) = basis [] + Real.sqrt 2 • antisymmetric := by
  ext w
  simp only [hankel_apply, antisymmetric, smul_smul, mul_inv_cancel₀ sqrt_two_ne, one_smul,
    lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply, basis_apply']
  by_cases h₀ : w = [] <;> by_cases h₁ : w = [false, true] <;>
    by_cases h₂ : w = [true, false] <;> by_cases h₃ : w = [false] <;>
    by_cases h₄ : w = [true] <;> simp_all

/-- The antisymmetric vector goes to `√2 · e_ε`: the second column of the block. -/
theorem hankel_antisymmetric : hankel antisymmetric = Real.sqrt 2 • basis [] := by
  have h : hankel (basis [false, true] - basis [true, false]) = (2 : ℝ) • basis [] := by
    ext w
    simp only [hankel_apply, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, basis_apply']
    by_cases h₀ : w = [] <;> by_cases h₁ : w = [false, true] <;>
      by_cases h₂ : w = [true, false] <;> by_cases h₃ : w = [false] <;>
      by_cases h₄ : w = [true] <;>
      norm_num [h₀, h₁, h₂, h₃, h₄, List.cons_ne_nil, List.cons.injEq]
  have k : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
    rw [inv_mul_eq_div, div_eq_iff sqrt_two_ne]; exact sqrt_two_mul_self.symm
  rw [antisymmetric, map_smul, h, smul_smul, k]

private theorem inner_basis_right (w : Word) (x : Fock) : ⟪x, basis w⟫ = x w := by
  rw [real_inner_comm, inner_basis]

private theorem inner_basis_basis (u v : Word) :
    ⟪basis u, basis v⟫ = if u = v then 1 else 0 := by
  rw [inner_basis, basis_apply']

/-- The two vectors spanning the block are orthonormal. -/
theorem block_orthonormal : Orthonormal ℝ ![basis [], antisymmetric] := by
  have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, sqrt_two_mul_self]; norm_num
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [antisymmetric, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_sub_right, inner_basis_basis, -inner_self_eq_norm_sq_to_K]
  linear_combination 2 * h

/-- The block eigenvector `√2 · e_ε + (e_ab - e_ba)/√2` has eigenvalue `2`. -/
theorem hankel_block_eigen_two :
    hankel (Real.sqrt 2 • basis [] + antisymmetric) =
      (2 : ℝ) • (Real.sqrt 2 • basis [] + antisymmetric) := by
  rw [map_add, map_smul, hankel_basis_nil, hankel_antisymmetric, smul_add, smul_smul,
    sqrt_two_mul_self]
  module

/-- The block eigenvector `e_ε - √2 · (e_ab - e_ba)/√2` has eigenvalue `-1`. -/
theorem hankel_block_eigen_neg_one :
    hankel (basis [] - Real.sqrt 2 • antisymmetric) =
      (-1 : ℝ) • (basis [] - Real.sqrt 2 • antisymmetric) := by
  rw [map_sub, map_smul, hankel_basis_nil, hankel_antisymmetric, smul_smul,
    sqrt_two_mul_self]
  module

/-- The symmetric two-letter vector `e_ab + e_ba` is in the kernel. -/
theorem hankel_symmetric_kernel :
    hankel (basis [false, true] + basis [true, false]) = 0 := by
  ext w
  simp only [hankel_apply, lp.coeFn_add, Pi.add_apply, basis_apply', lp.coeFn_zero,
    Pi.zero_apply]
  by_cases h₀ : w = [] <;> by_cases h₁ : w = [false, true] <;>
    by_cases h₂ : w = [true, false] <;> by_cases h₃ : w = [false] <;>
    by_cases h₄ : w = [true] <;> simp_all

/-- On the one-letter plane the example sends `e_a` to `-e_b`. -/
theorem hankel_basis_a : hankel (basis [false]) = -basis [true] := by
  ext w
  simp only [hankel_apply, basis_apply', lp.coeFn_neg, Pi.neg_apply]
  by_cases h₀ : w = [] <;> by_cases h₁ : w = [false, true] <;>
    by_cases h₂ : w = [true, false] <;> by_cases h₃ : w = [false] <;>
    by_cases h₄ : w = [true] <;> simp_all

/-- On the one-letter plane the example sends `e_b` to `e_a`. -/
theorem hankel_basis_b : hankel (basis [true]) = basis [false] := by
  ext w
  simp only [hankel_apply, basis_apply']
  by_cases h₀ : w = [] <;> by_cases h₁ : w = [false, true] <;>
    by_cases h₂ : w = [true, false] <;> by_cases h₃ : w = [false] <;>
    by_cases h₄ : w = [true] <;> simp_all

/-- The singular numbers of the example, in decreasing order (indexed from zero). -/
noncomputable def singularNumber : Fin 4 → ℝ := ![2, 1, 1, 1]

/-- The normalized block eigenvector for the eigenvalue `2`,
`(√2 · e_ε + (e_ab - e_ba)/√2)/√3 = (2 e_ε + e_ab - e_ba)/√6`. -/
noncomputable def topVector : Fock :=
  (Real.sqrt 6)⁻¹ • ((2 : ℝ) • basis [] + basis [false, true] - basis [true, false])

/-- The normalized block eigenvector for the eigenvalue `-1`,
`(e_ε - √2 · (e_ab - e_ba)/√2)/√3 = (e_ε - e_ab + e_ba)/√3`. -/
noncomputable def negVector : Fock :=
  (Real.sqrt 3)⁻¹ • (basis [] - basis [false, true] + basis [true, false])

/-- The right singular vectors. -/
noncomputable def rightSingular : Fin 4 → Fock :=
  ![topVector, negVector, basis [false], basis [true]]

/-- The left singular vectors. -/
noncomputable def leftSingular : Fin 4 → Fock :=
  ![topVector, -negVector, -basis [true], basis [false]]

theorem topVector_eq :
    topVector = (Real.sqrt 3)⁻¹ • (Real.sqrt 2 • basis [] + antisymmetric) := by
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h2 : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
    rw [inv_mul_eq_div, div_eq_iff sqrt_two_ne]; exact sqrt_two_mul_self.symm
  have k1 : (Real.sqrt 6)⁻¹ = (Real.sqrt 3)⁻¹ * (Real.sqrt 2)⁻¹ := by
    rw [h6, mul_inv, mul_comm]
  have k2 : (Real.sqrt 6)⁻¹ * 2 = (Real.sqrt 3)⁻¹ * Real.sqrt 2 := by
    rw [k1, mul_assoc, h2]
  rw [topVector, antisymmetric,
    show (Real.sqrt 3)⁻¹ • (Real.sqrt 2 • basis [] +
        (Real.sqrt 2)⁻¹ • (basis [false, true] - basis [true, false])) =
      ((Real.sqrt 3)⁻¹ * Real.sqrt 2) • basis [] +
        ((Real.sqrt 3)⁻¹ * (Real.sqrt 2)⁻¹) • (basis [false, true] - basis [true, false]) by
      module, ← k1, ← k2]
  module

theorem negVector_eq :
    negVector = (Real.sqrt 3)⁻¹ • (basis [] - Real.sqrt 2 • antisymmetric) := by
  rw [negVector, antisymmetric, smul_smul, mul_inv_cancel₀ sqrt_two_ne, one_smul]
  module

private theorem inv_sqrt_six_sq : (Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹ = 1 / 6 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

private theorem inv_sqrt_three_sq : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

private theorem inner_topVector (x : Fock) :
    ⟪topVector, x⟫ = (Real.sqrt 6)⁻¹ * (2 * x [] + x [false, true] - x [true, false]) := by
  simp only [topVector, real_inner_smul_left, inner_add_left, inner_sub_left, inner_basis]

private theorem inner_negVector (x : Fock) :
    ⟪negVector, x⟫ = (Real.sqrt 3)⁻¹ * (x [] - x [false, true] + x [true, false]) := by
  simp only [negVector, real_inner_smul_left, inner_add_left, inner_sub_left, inner_basis]

private theorem topVector_apply (w : Word) :
    topVector w = (Real.sqrt 6)⁻¹ * ((if w = [] then 2 else 0) +
      (if w = [false, true] then 1 else 0) - (if w = [true, false] then 1 else 0)) := by
  simp only [topVector, lp.coeFn_smul, lp.coeFn_add, lp.coeFn_sub, Pi.smul_apply,
    Pi.add_apply, Pi.sub_apply, smul_eq_mul, basis_apply']
  split_ifs <;> ring

private theorem negVector_apply (w : Word) :
    negVector w = (Real.sqrt 3)⁻¹ * ((if w = [] then 1 else 0) -
      (if w = [false, true] then 1 else 0) + (if w = [true, false] then 1 else 0)) := by
  simp only [negVector, lp.coeFn_smul, lp.coeFn_add, lp.coeFn_sub, Pi.smul_apply,
    Pi.add_apply, Pi.sub_apply, smul_eq_mul, basis_apply']

/-- The singular value decomposition of the example: `H x = Σ σᵢ ⟨uᵢ, x⟩ vᵢ`. -/
theorem hankel_svd (x : Fock) :
    hankel x = ∑ i, (singularNumber i * ⟪rightSingular i, x⟫) • leftSingular i := by
  have h6 := inv_sqrt_six_sq
  have h3 := inv_sqrt_three_sq
  ext w
  simp only [Fin.sum_univ_four, singularNumber, rightSingular, leftSingular,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, inner_topVector, inner_negVector, inner_basis,
    lp.coeFn_add, lp.coeFn_smul, lp.coeFn_neg, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
    smul_eq_mul, topVector_apply, negVector_apply, basis_apply', hankel_apply]
  by_cases h₀ : w = []
  · subst h₀
    simp only [if_true, List.nil_eq, reduceCtorEq, if_false]
    linear_combination
      (-4 * (2 * x [] + x [false, true] - x [true, false])) * h6 +
        (x [] - x [false, true] + x [true, false]) * h3
  by_cases h₁ : w = [false, true]
  · subst h₁
    simp
    linear_combination
      (-2 * (2 * x [] + x [false, true] - x [true, false])) * h6 -
        (x [] - x [false, true] + x [true, false]) * h3
  by_cases h₂ : w = [true, false]
  · subst h₂
    simp
    linear_combination
      (2 * (2 * x [] + x [false, true] - x [true, false])) * h6 +
        (x [] - x [false, true] + x [true, false]) * h3
  by_cases h₃ : w = [false]
  · subst h₃
    simp
  by_cases h₄ : w = [true]
  · subst h₄
    simp
  simp [h₀, h₁, h₂, h₃, h₄]

private theorem topVector_nil : topVector [] = (Real.sqrt 6)⁻¹ * 2 := by
  simp [topVector_apply]

private theorem topVector_ab : topVector [false, true] = (Real.sqrt 6)⁻¹ := by
  simp [topVector_apply]

private theorem topVector_ba : topVector [true, false] = -(Real.sqrt 6)⁻¹ := by
  simp [topVector_apply]

private theorem negVector_nil : negVector [] = (Real.sqrt 3)⁻¹ := by
  simp [negVector_apply]

private theorem negVector_ab : negVector [false, true] = -(Real.sqrt 3)⁻¹ := by
  simp [negVector_apply]

private theorem negVector_ba : negVector [true, false] = (Real.sqrt 3)⁻¹ := by
  simp [negVector_apply]

/-- The top singular vector is a unit vector. -/
theorem norm_topVector : ‖topVector‖ = 1 := by
  have h : ⟪topVector, topVector⟫ = 1 := by
    rw [inner_topVector, topVector_nil, topVector_ab, topVector_ba]
    linear_combination 6 * inv_sqrt_six_sq
  rw [norm_eq_sqrt_real_inner, h, Real.sqrt_one]

/-- The second singular vector is a unit vector. -/
theorem norm_negVector : ‖negVector‖ = 1 := by
  have h : ⟪negVector, negVector⟫ = 1 := by
    rw [inner_negVector, negVector_nil, negVector_ab, negVector_ba]
    linear_combination 3 * inv_sqrt_three_sq
  rw [norm_eq_sqrt_real_inner, h, Real.sqrt_one]

private theorem inner_topVector_negVector : ⟪topVector, negVector⟫ = 0 := by
  rw [inner_topVector, negVector_nil, negVector_ab, negVector_ba]
  ring

private theorem inner_negVector_topVector : ⟪negVector, topVector⟫ = 0 := by
  rw [real_inner_comm, inner_topVector_negVector]

private theorem inner_topVector_basis (w : Word) : ⟪topVector, basis w⟫ = topVector w :=
  inner_basis_right w topVector

private theorem inner_negVector_basis (w : Word) : ⟪negVector, basis w⟫ = negVector w :=
  inner_basis_right w negVector

/-- The right singular vectors are orthonormal. -/
theorem rightSingular_orthonormal : Orthonormal ℝ rightSingular := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [rightSingular, norm_topVector, norm_negVector, inner_topVector_negVector,
      inner_negVector_topVector, inner_topVector_basis, inner_negVector_basis, inner_basis,
      topVector_apply, negVector_apply]

/-- The left singular vectors are orthonormal. -/
theorem leftSingular_orthonormal : Orthonormal ℝ leftSingular := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [leftSingular, norm_topVector, norm_negVector, inner_topVector_negVector,
      inner_negVector_topVector, inner_topVector_basis, inner_negVector_basis, inner_basis,
      topVector_apply, negVector_apply, inner_neg_left, inner_neg_right]

/-- The singular numbers are positive. -/
theorem singularNumber_pos (i : Fin 4) : 0 < singularNumber i := by
  fin_cases i <;> simp [singularNumber]

/-- The transpose of the example, given by its matrix entries. -/
noncomputable def hankelTranspose : Operator :=
  unit [] [] + unit [false, true] [] - unit [true, false] [] + unit [] [false, true] -
    unit [] [true, false] + unit [true] [false] - unit [false] [true]

private theorem inner_unit_left (u v : Word) (x y : Fock) : ⟪unit u v x, y⟫ = x v * y u := by
  have : unit u v x = lp.single 2 u (x v) := by
    ext w; rw [unit_apply]; simp [lp.single_apply, Pi.single_apply]
  rw [this, lp.inner_single_left]
  simp [mul_comm]

private theorem inner_unit_right (u v : Word) (x y : Fock) : ⟪x, unit u v y⟫ = x u * y v := by
  rw [real_inner_comm, inner_unit_left, mul_comm]

/-- The adjoint of the example is its transpose. -/
theorem adjoint_hankel : ContinuousLinearMap.adjoint hankel = hankelTranspose := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [hankelTranspose, hankel, add_apply,
    sub_apply, inner_add_left, inner_sub_left, inner_add_right,
    inner_sub_right, inner_unit_left, inner_unit_right]

private theorem hankelTranspose_apply (x : Fock) (w : Word) :
    hankelTranspose x w = if w = [] then x [] + x [false, true] - x [true, false]
      else if w = [false, true] then x []
      else if w = [true, false] then -x []
      else if w = [false] then -x [true]
      else if w = [true] then x [false] else 0 := by
  simp only [hankelTranspose, add_apply, sub_apply,
    lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply, unit_apply]
  by_cases h₀ : w = [] <;> by_cases h₁ : w = [false, true] <;>
    by_cases h₂ : w = [true, false] <;> by_cases h₃ : w = [false] <;>
    by_cases h₄ : w = [true] <;> simp_all

/-- `H* H = Σ σᵢ² ⟨uᵢ, ·⟩ uᵢ`: the right singular vectors are eigenvectors of `H* H` with
eigenvalues `4, 1, 1, 1`, and `H* H` vanishes on their orthogonal complement. -/
theorem adjoint_hankel_comp (x : Fock) :
    ContinuousLinearMap.adjoint hankel (hankel x) =
      ∑ i, (singularNumber i ^ 2 * ⟪rightSingular i, x⟫) • rightSingular i := by
  have h6 := inv_sqrt_six_sq
  have h3 := inv_sqrt_three_sq
  rw [adjoint_hankel]
  ext w
  simp only [Fin.sum_univ_four, singularNumber, rightSingular,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, inner_topVector, inner_negVector, inner_basis,
    lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, topVector_apply, negVector_apply, basis_apply', hankelTranspose_apply]
  by_cases h₀ : w = []
  · subst h₀
    simp [hankel_apply]
    linear_combination
      (-8 * (2 * x [] + x [false, true] - x [true, false])) * h6 -
        (x [] - x [false, true] + x [true, false]) * h3
  by_cases h₁ : w = [false, true]
  · subst h₁
    simp [hankel_apply]
    linear_combination
      (-4 * (2 * x [] + x [false, true] - x [true, false])) * h6 +
        (x [] - x [false, true] + x [true, false]) * h3
  by_cases h₂ : w = [true, false]
  · subst h₂
    simp [hankel_apply]
    linear_combination
      (4 * (2 * x [] + x [false, true] - x [true, false])) * h6 -
        (x [] - x [false, true] + x [true, false]) * h3
  by_cases h₃ : w = [false]
  · subst h₃
    simp [hankel_apply]
  by_cases h₄ : w = [true]
  · subst h₄
    simp [hankel_apply]
  simp [h₀, h₁, h₂, h₃, h₄]

end WordHankelGap
