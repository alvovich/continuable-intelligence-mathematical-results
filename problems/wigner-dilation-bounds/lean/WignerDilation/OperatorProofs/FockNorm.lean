import WignerDilation.OperatorProofs.FockEffects
import WignerDilation.OperatorProofs.ShiftNorm
import WignerDilation.OperatorProofs.ScaleArithmetic

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open scoped BigOperators
open ContinuousLinearMap

variable {ι : Type*} [DecidableEq ι]

/-- The unit vacuum vector in the full Fock representation. -/
noncomputable def vacuumVector : WordFock ι := lp.single 2 [] (1 : ℂ)

theorem norm_vacuumVector : ‖(vacuumVector : WordFock ι)‖ = 1 := by
  simp [vacuumVector]

theorem creation_adjoint_vacuum (i : ι) :
    (creation i).adjoint (vacuumVector : WordFock ι) = 0 := by
  ext w
  simp [creation_adjoint_apply, vacuumVector, lp.single_apply]

/-- Each free semicircular operator has norm two on the full Fock space. -/
theorem semicircular_norm (i : ι) : ‖semicircular i‖ = 2 := by
  change ‖creation i + star (creation i)‖ = 2
  have hV : Isometry (creation i) := (creationIsometry i).isometry
  exact isometry_add_adjoint_norm hV (vacuumVector : WordFock ι)
    (norm_vacuumVector (ι := ι)) (creation_adjoint_vacuum i)

/-- The scale of the half-scaled semicircular tuple is exactly one. -/
theorem semicircular_half_dilation_constant [Finite ι] [Nonempty ι] :
    operatorDilationConstant (fun i : ι ↦ (2 : ℝ)⁻¹ • semicircular i) = 1 := by
  let _ := Fintype.ofFinite ι
  let Y (i : ι) := (2 : ℝ)⁻¹ • semicircular i
  have h : (1 : ℝ) ∈ admissibleScales Y := by
    refine ⟨zero_lt_one, ?_⟩
    have hv := (fockEffects_joint (ι := ι)).hasNormalDilation
    have hh : (fun i ↦ (1 : ℝ)⁻¹ • Y i) = Y := by
      funext i
      rw [inv_one, one_smul]
    change HasNormalDilation (fun i ↦ (1 : ℝ)⁻¹ • Y i)
    rw [hh]
    exact hv
  apply le_antisymm (operatorDilationConstant_le_of_admissible h)
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have hc := norm_le_operatorDilationConstant ⟨1, h⟩ i
  change ‖(2 : ℝ)⁻¹ • semicircular i‖ ≤ _ at hc
  rw [norm_smul, semicircular_norm, Real.norm_of_nonneg (by norm_num)] at hc
  norm_num at hc
  exact hc

/-- The normalized sum of creations is an isometry. Consequently, the norm of the
sum of the unscaled semicircular operators is twice the square root of the arity. -/
theorem semicircular_sum_norm [Fintype ι] [Nonempty ι] :
    ‖∑ i : ι, semicircular i‖ = 2 * Real.sqrt (Fintype.card ι) := by
  let d : ℝ := Fintype.card ι
  let t := (Real.sqrt d)⁻¹
  let Q : FockOperator ι := ∑ i : ι, creation i
  let V := t • Q
  have hd : 0 < d := by dsimp [d]; positivity
  have ht : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr hd)
  have hQ : star Q * Q = d • (1 : FockOperator ι) := by
    simp only [Q, star_sum, Finset.sum_mul, Finset.mul_sum, creation_adjoint_mul]
    simp [d, Nat.cast_smul_eq_nsmul]
  have hVstar : star V = t • star Q := by
    change star ((t : ℂ) • Q) = (t : ℂ) • star Q
    rw [star_smul, Complex.star_def, Complex.conj_ofReal]
  have hV₁ : star V * V = 1 := by
    rw [hVstar]
    change (t • star Q) * (t • Q) = 1
    rw [smul_mul_assoc, mul_smul_comm, hQ, smul_smul, smul_smul]
    have htd : t * t * d = 1 := by
      dsimp [t]
      have hnon := (Real.sqrt_pos.mpr hd).ne'
      field_simp
      nlinarith [Real.sq_sqrt hd.le]
    rw [htd, one_smul]
  have hV : Isometry V := V.isometry_iff_adjoint_comp_self.mpr hV₁
  have hVac : V.adjoint vacuumVector = 0 := by
    change (star V) vacuumVector = 0
    rw [hVstar]
    simp only [Q, star_sum, smul_apply, sum_apply, star_eq_adjoint, creation_adjoint_vacuum,
      Finset.sum_const_zero, smul_zero]
  have hv := isometry_add_adjoint_norm hV vacuumVector norm_vacuumVector hVac
  have ha : V + star V = t • ∑ i : ι, semicircular i := by
    rw [hVstar]
    simp only [V, Q, star_sum, semicircular, Finset.sum_add_distrib, smul_add]
  rw [ha, norm_smul, Real.norm_of_nonneg ht.le] at hv
  have hdiv : ‖∑ i : ι, semicircular i‖ = 2 / t :=
    (eq_div_iff ht.ne').mpr (by exact (mul_comm _ _).trans hv)
  rw [hdiv]
  simp [t, d]

end WignerDilation.OperatorProofs
