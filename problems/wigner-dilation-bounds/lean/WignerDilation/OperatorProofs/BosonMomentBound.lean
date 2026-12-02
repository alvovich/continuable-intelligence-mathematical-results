import WignerDilation.OperatorProofs.BosonMoments
import Mathlib.Analysis.CStarAlgebra.Matrix

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # A uniform cutoff norm controls the actual Gaussian trace moments -/

namespace WignerDilation.OperatorProofs

open BigOperators Matrix MeasureTheory ProbabilityTheory BosonOccupation WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι I : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype I] [DecidableEq I] [Nonempty I]

private theorem norm_entry_le_l2OpNorm {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (A : Matrix U V ℂ) (i : U) (j : V) : ‖A i j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ V := PiLp.single 2 j 1
  have h := Matrix.l2_opNorm_mulVec A e
  have hx : ‖e‖ = 1 := by simp [e]
  rw [hx, mul_one] at h
  have hcoord : ((EuclideanSpace.equiv U ℂ).symm (A *ᵥ e)) i = A i j := by
    change (A *ᵥ Pi.single j 1) i = A i j
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  have hle := PiLp.norm_apply_le ((EuclideanSpace.equiv U ℂ).symm (A *ᵥ e)) i
  rw [hcoord] at hle
  exact hle.trans h

omit [Nonempty I] in
private theorem bosonVacuum_gram (p : ℕ) :
    ((bosonVacuum (ι := ι) (I := I) p)ᴴ * bosonVacuum (ι := ι) (I := I) p) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (i, BosonOccupation.vacuum (ι := ι) p)]
  · simp [bosonVacuum, Matrix.one_apply]
  · rintro ⟨k, x⟩ _ h
    have h' : ¬ (k = i ∧ x = BosonOccupation.vacuum (ι := ι) p) := by
      rintro ⟨rfl, rfl⟩
      exact h rfl
    simp [bosonVacuum, h']
  · simp

private theorem norm_bosonVacuum (p : ℕ) : ‖bosonVacuum (ι := ι) (I := I) p‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (bosonVacuum (ι := ι) (I := I) p)
  rw [bosonVacuum_gram, CStarRing.norm_one] at h
  nlinarith [norm_nonneg (bosonVacuum (ι := ι) (I := I) p)]

/-- A uniform norm bound on the growing recurrence controls its power. -/
theorem norm_bosonPower_le (C : Matrix I I ℂ) (B : ι → Matrix I I ℂ) (p : ℕ)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ j < p, ‖bosonStep C B j‖ ≤ b) :
    ‖bosonPower C B p‖ ≤ b ^ p := by
  induction p with
  | zero => simp only [bosonPower_zero, norm_bosonVacuum, pow_zero, le_refl]
  | succ p ih =>
    rw [bosonPower_succ, pow_succ']
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    exact mul_le_mul (h p (Nat.lt_succ_self _))
      (ih (fun j hj => h j (hj.trans (Nat.lt_succ_self _)))) (norm_nonneg _) hb

/-- The actual Gaussian trace moment has the norm bound from the finite Hermite model. -/
theorem integral_gaussian_pencil_realTrace_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {G : ι → Ω → ℝ}
    (C : Matrix I I ℂ) (B : ι → Matrix I I ℂ) (hi : iIndepFun G μ)
    (hg : ∀ q, HasLaw (G q) (gaussianReal 0 1) μ) (p : ℕ)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ j < p, ‖bosonStep C B j‖ ≤ b) :
    (∫ ω, (Matrix.trace ((C + ∑ q, (G q ω : ℂ) • B q) ^ p)).re ∂μ) ≤
      (Fintype.card I : ℝ) * b ^ p := by
  rw [integral_boson_pencil_realTrace C B hi hg]
  change (Complex.reCLM (∑ i, bosonPower C B p (i, BosonOccupation.vacuum p) i)) ≤ _
  rw [map_sum]
  calc
    _ ≤ ∑ _ : I, b ^ p := Finset.sum_le_sum fun i _ =>
      (Complex.re_le_norm _).trans
        ((norm_entry_le_l2OpNorm _ _ _).trans (norm_bosonPower_le C B p hb h))
    _ = _ := by simp [nsmul_eq_mul]

end

end WignerDilation.OperatorProofs
