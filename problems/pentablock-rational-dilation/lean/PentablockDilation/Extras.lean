import PentablockDilation.Main

/-!
# Further facts stated in the note

The unitary block matrix of the triple of shifts and its polynomial joint spectrum, the second
necessary inequality, the row `(a, s / 2)`, the triple `(E₁₂, E₁₃, 0)`, the literal reading of an
isometric dilation, and complete spectral sets.
-/

set_option autoImplicit false

open Set
open scoped ComplexConjugate InnerProductSpace

namespace PentablockDilation

universe u v w

/-! ## The triple of shifts and the polynomial joint spectrum -/

/-- A commuting normal tuple with joint spectrum in `X`, relative to any algebra of operators, is a
tuple with joint spectrum in `X` as used here. -/
theorem isNormalTupleIn_of_jointSpectrumIn {d : ℕ} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : Set (Fin d → ℂ)} {N : Fin d → (H →L[ℂ] H)}
    (hc : ∀ i j, Commute (N i) (N j)) (hn : ∀ i, IsStarNormal (N i))
    (S : Subalgebra ℂ (H →L[ℂ] H)) (hS : jointSpectrumIn S N ⊆ X) : IsNormalTupleIn X N :=
  ⟨hc, hn, (jointSpectrum_subset_jointSpectrumIn S N).trans hS⟩

/-- The unitary block matrix of the triple `(U, 0, W)` of shifts. -/
noncomputable def shiftBlock : Matrix (Fin 2) (Fin 2) (L2 →L[ℂ] L2) :=
  !![0, -(star (permOp shiftA) * permOp shiftP); permOp shiftA, 0]

theorem shift_commute : Commute (permOp shiftA) (permOp shiftP) := by
  rw [Commute, SemiconjBy, permOp_mul, permOp_mul, shift_comm]

theorem permOp_mul_star (σ : Equiv.Perm (ℤ × ℤ)) : permOp σ * star (permOp σ) = 1 := by
  rw [star_permOp, permOp_mul, mul_inv_cancel, permOp_one]

theorem permOp_isStarNormal (σ : Equiv.Perm (ℤ × ℤ)) : IsStarNormal (permOp σ) :=
  ⟨by rw [Commute, SemiconjBy, star_permOp_mul, permOp_mul_star]⟩

theorem shift_entry : star (permOp shiftA) * permOp shiftP = permOp (shiftA⁻¹ * shiftP) := by
  rw [star_permOp, permOp_mul]

/-- Condition (5) of [PT], Theorem 4.2, for the triple `(U, 0, W)` of shifts: the block matrix is
unitary, its entries are commuting normal operators, its diagonal entries are equal, and the triple
is `(U₂₁, U₁₁ + U₂₂, U₁₁ U₂₂ - U₁₂ U₂₁)`. -/
theorem shiftBlock_condition :
    shiftBlock.conjTranspose * shiftBlock = 1 ∧ shiftBlock * shiftBlock.conjTranspose = 1 ∧
      (∀ i j k l, Commute (shiftBlock i j) (shiftBlock k l)) ∧
      (∀ i j, IsStarNormal (shiftBlock i j)) ∧ shiftBlock 0 0 = shiftBlock 1 1 ∧
      ![permOp shiftA, 0, permOp shiftP] = ![shiftBlock 1 0, shiftBlock 0 0 + shiftBlock 1 1,
        shiftBlock 0 0 * shiftBlock 1 1 - shiftBlock 0 1 * shiftBlock 1 0] := by
  have hc : Commute (permOp (shiftA⁻¹ * shiftP)) (permOp shiftA) := by
    rw [Commute, SemiconjBy, permOp_mul, permOp_mul]
    congr 1
    rw [mul_assoc, ← shift_comm, inv_mul_cancel_left, mul_inv_cancel_left]
  have hB : shiftBlock = !![0, -permOp (shiftA⁻¹ * shiftP); permOp shiftA, 0] := by
    rw [shiftBlock, shift_entry]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hB]
    ext1 i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, star_permOp_mul]
  · rw [hB]
    ext1 i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, permOp_mul_star]
  · rw [hB]
    intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [hc, hc.symm]
  · rw [hB]
    intro i j
    fin_cases i <;> fin_cases j
    · exact IsStarNormal.zero
    · exact (permOp_isStarNormal _).neg
    · exact permOp_isStarNormal _
    · exact IsStarNormal.zero
  · rw [hB]; simp
  · rw [hB]
    have h : permOp (shiftA⁻¹ * shiftP) * permOp shiftA = permOp shiftP := by
      rw [hc.eq, permOp_mul, mul_inv_cancel_left]
    funext i
    fin_cases i <;> simp [h]

/-- The origin lies in the polynomial joint spectrum of the triple of shifts. -/
theorem zero_mem_polynomialJointSpectrum_shift :
    (0 : Fin 3 → ℂ) ∈ polynomialJointSpectrum ![permOp shiftA, 0, permOp shiftP] := by
  obtain ⟨j, hj⟩ := dilates_shift
  exact zero_mem_polynomialJointSpectrum j _ isUnitaryOf_shift.1 hj

/-- The triple of shifts is not a pentablock unitary in the literal polynomial reading, although it
is one here (`isUnitaryOf_shift`) and satisfies condition (5) of [PT], Theorem 4.2
(`shiftBlock_condition`). -/
theorem shift_not_polynomial_reading :
    ¬ polynomialJointSpectrum ![permOp shiftA, 0, permOp shiftP] ⊆
      distinguishedBoundary pentablock := by
  obtain ⟨j, hj⟩ := dilates_shift
  exact zero_no_dilation_polynomial_reading j _ isUnitaryOf_shift.1 hj

/-! ## The second necessary inequality -/

/-- Necessary condition for a dilation: `A* A + S* S / 4 ≤ 1`. -/
theorem HasDilationIn.bound_right {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : Fin 3 → (H →L[ℂ] H)}
    (h : HasDilationIn.{u, v, w} (closure pentablock) T) (x : H) :
    ‖T 0 x‖ ^ 2 + ‖T 1 x‖ ^ 2 / 4 ≤ ‖x‖ ^ 2 := by
  obtain ⟨L, i1, i2, i3, j, N, hN, hd⟩ := h.normal
  have hT : ∀ i, T i = (ContinuousLinearMap.adjoint j.toContinuousLinearMap) ∘L N i ∘L
      j.toContinuousLinearMap := fun i => by
    have h1 := hd (Finsupp.single i 1 : Fin 3 →₀ ℕ)
    rwa [monomialAt_single, monomialAt_single] at h1
  have hle : ∀ i, ‖T i x‖ ≤ ‖star (N i) (j x)‖ := fun i => by
    have hnorm : ‖star (N i) (j x)‖ = ‖N i (j x)‖ :=
      (ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint.1 (hN.2.1 i) (j x)).symm
    have happ : T i x = ContinuousLinearMap.adjoint j.toContinuousLinearMap (N i (j x)) := by
      rw [hT i]; rfl
    rw [hnorm, happ]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [LinearIsometryEquiv.norm_map]
    exact j.norm_toContinuousLinearMap_le
  have h1 := normal_bound hN (j x)
  rw [j.norm_map] at h1
  have e0 := pow_le_pow_left₀ (norm_nonneg _) (hle 0) 2
  have e1 := pow_le_pow_left₀ (norm_nonneg _) (hle 1) 2
  linarith

/-! ## The row `(a, s / 2)` -/

theorem modelOp_apply (c x y : ℂ) (v : E3) :
    modelOp c x y v = !₂[c * v 0 + (v 1 * x + v 2 * y), c * v 1, c * v 2] := by
  ext i
  rw [modelOp, Matrix.ofLp_toEuclideanCLM]
  fin_cases i <;>
    simp [model, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm, add_assoc]

/-- The row `(a, s / 2)` has norm at most one on the closed pentablock. -/
theorem scaled_row_le {z : Fin 3 → ℂ} (hz : z ∈ closure pentablock) :
    ‖z 0‖ ^ 2 + ‖z 1 / 2‖ ^ 2 ≤ 1 := by
  have h := (bounds_of_mem hz).1
  rw [norm_div, Complex.norm_ofNat]
  linarith [h, (by ring : (‖z 1‖ / 2) ^ 2 = ‖z 1‖ ^ 2 / 4)]

theorem row_triple_apply (x y : E3) : triple 0 x + triple 1 ((2⁻¹ : ℂ) • y) =
    !₂[x 1 + y 2, 0, 0] := by
  have h0 : triple 0 = modelOp 0 1 0 := rfl
  have h1 : triple 1 = modelOp 0 0 2 := rfl
  rw [h0, h1, modelOp_apply, modelOp_apply]
  ext i
  fin_cases i <;> simp [mul_right_comm]

/-- The row `(A, S / 2) = (E₁₂, E₁₃)` of the triple, as an operator from `H ⊕ H` to `H`, has norm
`√2`: the bound and a pair of vectors at which it is attained. -/
theorem row_triple : (∀ x y : E3, ‖triple 0 x + triple 1 ((2⁻¹ : ℂ) • y)‖ ^ 2 ≤
      2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) ∧
    ∃ x y : E3, (x ≠ 0 ∨ y ≠ 0) ∧ ‖triple 0 x + triple 1 ((2⁻¹ : ℂ) • y)‖ ^ 2 =
      2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  constructor
  · intro x y
    rw [row_triple_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, norm_zero]
    have h := norm_add_le (x 1) (y 2)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith [sq_nonneg (‖x 1‖ - ‖y 2‖), sq_nonneg ‖x 0‖, sq_nonneg ‖x 2‖, sq_nonneg ‖y 0‖,
      sq_nonneg ‖y 1‖]
  · refine ⟨EuclideanSpace.single 1 1, EuclideanSpace.single 2 1, Or.inl ?_, ?_⟩
    · intro h
      have := congrArg (fun v : E3 => v 1) h
      simp at this
    · rw [row_triple_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      simp
      norm_num

/-- `x x* E₁₁` as a product of rows. -/
theorem model_mul_star (x y : ℂ) : model 0 x y * star (model 0 x y) =
    Matrix.diagonal ![x * conj x + y * conj y, 0, 0] := by
  rw [Matrix.star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [model, Matrix.conjTranspose_apply]

/-- `A A* + S S* / 4 = 2 E₁₁` for the triple. -/
theorem triple_defect : triple 0 * star (triple 0) + (4⁻¹ : ℂ) • (triple 1 * star (triple 1)) =
    Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (Matrix.diagonal ![2, 0, 0]) := by
  have h0 : triple 0 = modelOp 0 1 0 := rfl
  have h1 : triple 1 = modelOp 0 0 2 := rfl
  rw [h0, h1, modelOp, modelOp, ← map_star, ← map_star, ← map_mul, ← map_mul, ← map_smul, ← map_add,
    model_mul_star, model_mul_star]
  congr 1
  rw [← Matrix.diagonal_smul, Matrix.diagonal_add]
  congr 1
  funext i
  fin_cases i <;> simp [Complex.conj_ofNat]
  norm_num

/-! ## The triple `(E₁₂, E₁₃, 0)` -/

/-- The triple `(E₁₂, E₁₃, 0)`. -/
noncomputable def ballTriple : Fin 3 → (E3 →L[ℂ] E3) :=
  ![modelOp 0 1 0, modelOp 0 0 1, modelOp 0 0 0]

/-- `A A* + S S* / 4 = (5 / 4) E₁₁` for the triple `(E₁₂, E₁₃, 0)`. -/
theorem ballTriple_defect : ballTriple 0 * star (ballTriple 0) +
      (4⁻¹ : ℂ) • (ballTriple 1 * star (ballTriple 1)) =
    Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (Matrix.diagonal ![5 / 4, 0, 0]) := by
  have h0 : ballTriple 0 = modelOp 0 1 0 := rfl
  have h1 : ballTriple 1 = modelOp 0 0 1 := rfl
  rw [h0, h1, modelOp, modelOp, ← map_star, ← map_star, ← map_mul, ← map_mul, ← map_smul, ← map_add,
    model_mul_star, model_mul_star]
  congr 1
  rw [← Matrix.diagonal_smul, Matrix.diagonal_add]
  congr 1
  funext i
  fin_cases i <;> simp
  norm_num

theorem ballTriple_commute (i j : Fin 3) : Commute (ballTriple i) (ballTriple j) := by
  fin_cases i <;> fin_cases j <;> simp [ballTriple, Commute, SemiconjBy, modelOp_mul]

theorem polyEval_ballTriple (p : MvPolynomial (Fin 3) ℂ) :
    polyEval ballTriple p = modelOp (MvPolynomial.eval 0 p)
      (MvPolynomial.eval 0 (MvPolynomial.pderiv 0 p))
      (MvPolynomial.eval 0 (MvPolynomial.pderiv 1 p)) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [polyEval_C, ← modelOp_one, modelOp_smul]; simp
  | add p q hp hq =>
    rw [polyEval_add _ ballTriple_commute, hp, hq, modelOp_add]
    simp only [map_add]
  | mul_X p k hp =>
    rw [polyEval_mul _ ballTriple_commute, hp, polyEval_X]
    fin_cases k
    · simp [ballTriple, modelOp_mul, Derivation.leibniz, MvPolynomial.pderiv_X]
    · simp [ballTriple, modelOp_mul, Derivation.leibniz, MvPolynomial.pderiv_X]
    · simp [ballTriple, modelOp_mul, Derivation.leibniz, MvPolynomial.pderiv_X]

/-- The triple `(E₁₂, E₁₃, 0)` is a pentablock contraction (a case of [PT], Proposition 2.18). -/
theorem isContractionOf_ballTriple : IsContractionOf pentablock ballTriple := by
  refine ⟨ballTriple_commute, fun p C hC => ?_⟩
  rw [polyEval_ballTriple]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlt : ∀ z ∈ closure pentablock,
      ‖MvPolynomial.eval z p / MvPolynomial.eval z (1 : MvPolynomial (Fin 3) ℂ)‖ < C + ε :=
    fun z hz => by
      rw [map_one, div_one]
      exact (hC z hz).trans_lt (lt_add_of_pos_right C hε)
  have h0 := hlt 0 zero_mem_closure_pentablock
  have hC0 : 0 < C + ε := (norm_nonneg _).trans_lt h0
  refine norm_modelOp_le hC0 fun a b hab => ?_
  let t : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b / 2‖ ^ 2)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = ‖a‖ ^ 2 + ‖b / 2‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hb2 : ‖b / 2‖ ^ 2 = ‖b‖ ^ 2 / 4 := by
    rw [norm_div, Complex.norm_ofNat]; ring
  have ht1 : t ≤ 1 := by nlinarith [sq_nonneg ‖b‖]
  have htpos : 0 < t := by
    refine lt_of_le_of_ne ht0 fun h => ?_
    rw [← h, hb2] at ht2
    nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 htpos.ne'
  have h1 := derivative_bound (p := p) (q := 1) (fun z _ => by simp) hlt
    (a := a / t) (b := b / 2 / t) (by
      rw [norm_div, norm_div _ (t : ℂ), Complex.norm_real, Real.norm_of_nonneg ht0, div_pow,
        div_pow, ← add_div, ← ht2, div_self (pow_ne_zero 2 htpos.ne')])
  have hd : ∀ i, quotDeriv i p 1 = MvPolynomial.eval 0 (MvPolynomial.pderiv i p) := fun i => by
    simp [quotDeriv]
  rw [hd, hd, map_one, div_one] at h1
  have e : a / t * MvPolynomial.eval 0 (MvPolynomial.pderiv 0 p) +
      2 * (b / 2 / t) * MvPolynomial.eval 0 (MvPolynomial.pderiv 1 p) =
      (a * MvPolynomial.eval 0 (MvPolynomial.pderiv 0 p) +
        b * MvPolynomial.eval 0 (MvPolynomial.pderiv 1 p)) / t := by
    field_simp
  rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg ht0, ← mul_div_assoc,
    div_le_iff₀ htpos] at h1
  refine h1.trans (mul_le_of_le_one_right ?_ ht1)
  rw [map_one, div_one] at h0
  nlinarith [norm_nonneg (MvPolynomial.eval (0 : Fin 3 → ℂ) p)]

/-- The triple `(E₁₂, E₁₃, 0)` has no dilation either. -/
theorem not_hasDilationIn_ballTriple :
    ¬ HasDilationIn.{0, v, w} (closure pentablock) ballTriple := by
  intro h
  have hb := h.bound (EuclideanSpace.single 0 1)
  have hn : ∀ i : Fin 3, ‖(EuclideanSpace.single i 1 : E3)‖ = 1 := fun i => by simp
  have h0 : ‖(1 : ℂ)‖ ≤ ‖star (ballTriple 0) (EuclideanSpace.single 0 1)‖ :=
    le_norm_star_apply (hn 0) (hn 1) ((modelOp_single_one 0 1 0).trans (vec_eq_smul_single 1))
  have h1 : ‖(1 : ℂ)‖ ≤ ‖star (ballTriple 1) (EuclideanSpace.single 0 1)‖ :=
    le_norm_star_apply (hn 0) (hn 2) ((modelOp_single_two 0 0 1).trans (vec_eq_smul_single 1))
  rw [hn 0] at hb
  rw [norm_one] at h0 h1
  nlinarith

/-! ## The literal reading of an isometric dilation -/

/-- If `V` extends to `N` along an isometric embedding `e` and `V` dilates `T` along `j`, then `N`
dilates `T` along `e ∘ j`. -/
theorem dilates_of_extension {d : ℕ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {L : Type w} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {T : Fin d → (H →L[ℂ] H)} {V : Fin d → (K →L[ℂ] K)} {N : Fin d → (L →L[ℂ] L)} (j : H →ₗᵢ[ℂ] K)
    (e : K →ₗᵢ[ℂ] L) (hV : ∀ i x, N i (e x) = e (V i x)) (hd : Dilates j T V) :
    Dilates (e.comp j) T N := by
  intro α
  have hpow : ∀ i (n : ℕ) x, (N i ^ n) (e x) = e ((V i ^ n) x) := fun i n => by
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [pow_succ, pow_succ]; simp [hV, ih]
  have hmon : ∀ x, monomialAt N α (e x) = e (monomialAt V α x) := by
    have : ∀ (l : List (Fin d)) x, (l.map fun i => N i ^ α i).prod (e x) =
        e ((l.map fun i => V i ^ α i).prod x) := fun l => by
      induction l with
      | nil => intro x; simp
      | cons a l ih => intro x; simp [ih, hpow]
    intro x
    have h := this (List.finRange d) x
    rwa [← List.ofFn_eq_map, ← List.ofFn_eq_map] at h
  rw [hd α]
  ext1 x
  refine ext_inner_left ℂ fun y => ?_
  simp [ContinuousLinearMap.adjoint_inner_right, hmon]

/-- In the literal polynomial reading the zero triple on a nonzero space has no isometric dilation:
if `V` dilates it and extends to a commuting triple `N`, then the polynomial joint spectrum of `N`
is not contained in the distinguished boundary. -/
theorem zero_no_isometric_dilation_polynomial_reading {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {K : Type v} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {L : Type w} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] (j : H →ₗᵢ[ℂ] K) (V : Fin 3 → (K →L[ℂ] K))
    (e : K →ₗᵢ[ℂ] L) (N : Fin 3 → (L →L[ℂ] L)) (hc : ∀ i k, Commute (N i) (N k))
    (hV : ∀ i x, N i (e x) = e (V i x)) (hd : Dilates j (0 : Fin 3 → (H →L[ℂ] H)) V) :
    ¬ polynomialJointSpectrum N ⊆ distinguishedBoundary pentablock :=
  zero_no_dilation_polynomial_reading (e.comp j) N hc (dilates_of_extension j e hV hd)

/-! ## Complete spectral sets -/

open scoped Matrix.Norms.L2Operator in
/-- `X` is a complete spectral set for `T` ([PT], Definition 1.1, with matrices of polynomials): the
norm of the operator matrix `f(T)` is written as a bound on tuples of vectors. -/
def IsCompleteSpectralSet {d : ℕ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (X : Set (Fin d → ℂ)) (T : Fin d → (H →L[ℂ] H)) : Prop :=
  ∀ (n : ℕ) (f : Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) ℂ)) (C : ℝ),
    (∀ z ∈ X, ‖f.map (MvPolynomial.eval z)‖ ≤ C) →
    ∀ x : Fin n → H, ∑ i, ‖∑ j, polyEval T (f i j) (x j)‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖x j‖ ^ 2

open scoped Matrix.Norms.L2Operator in
/-- The closed pentablock is not a complete spectral set for the triple: the row `(a, s / 2)`. -/
theorem not_isCompleteSpectralSet_triple :
    ¬ IsCompleteSpectralSet (closure pentablock) triple := by
  intro h
  let M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3) ℂ) :=
    !![MvPolynomial.X 0, MvPolynomial.C (2⁻¹) * MvPolynomial.X 1; 0, 0]
  let x : Fin 2 → E3 := ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]
  have hM : ∀ z ∈ closure pentablock, ‖M.map (MvPolynomial.eval z)‖ ≤ 1 := by
    intro z hz
    have hs := scaled_row_le hz
    refine (Matrix.l2_opNorm_def _).trans_le ?_
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    have e : ∑ i, ‖((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (M.map (MvPolynomial.eval z))) y).ofLp i‖ ^ 2 =
        ‖z 0 * y.ofLp 0 + 2⁻¹ * z 1 * y.ofLp 1‖ ^ 2 := by
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    refine (le_of_eq e).trans ?_
    rw [norm_div, Complex.norm_ofNat] at hs
    have h1 := norm_add_le (z 0 * y.ofLp 0) (2⁻¹ * z 1 * y.ofLp 1)
    rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_ofNat] at h1
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    rw [Fin.sum_univ_two]
    nlinarith [sq_nonneg (‖z 0‖ * ‖y.ofLp 1‖ - ‖z 1‖ / 2 * ‖y.ofLp 0‖),
      mul_nonneg (sub_nonneg.2 hs) (add_nonneg (sq_nonneg ‖y.ofLp 0‖) (sq_nonneg ‖y.ofLp 1‖))]
  have key := h 2 M 1 hM x
  have hC : polyEval triple (MvPolynomial.C (2⁻¹ : ℂ) * MvPolynomial.X 1) =
      (2⁻¹ : ℂ) • triple 1 := by
    rw [polyEval_mul _ triple_commute, polyEval_C, polyEval_X, smul_mul_assoc, one_mul]
  have h0 : polyEval triple (0 : MvPolynomial (Fin 3) ℂ) = 0 := by simp [polyEval]
  have e0 : ∑ j, polyEval triple (M 0 j) (x j) =
      triple 0 (EuclideanSpace.single 1 1) + triple 1 ((2⁻¹ : ℂ) • EuclideanSpace.single 2 1) := by
    simp [M, x, Fin.sum_univ_two, hC, polyEval_X]
  have e1 : ∑ j, polyEval triple (M 1 j) (x j) = 0 := by
    simp [M, Fin.sum_univ_two, h0]
  have n0 : ‖triple 0 (EuclideanSpace.single 1 1) +
      triple 1 ((2⁻¹ : ℂ) • EuclideanSpace.single 2 1)‖ ^ 2 = 4 := by
    rw [row_triple_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
    norm_num
  have n1 : ∑ j, ‖x j‖ ^ 2 = 2 := by
    simp [x, Fin.sum_univ_two]
    norm_num
  rw [Fin.sum_univ_two, e0, e1, n0, n1, norm_zero] at key
  norm_num at key

end PentablockDilation
