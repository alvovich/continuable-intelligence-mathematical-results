import WignerDilation.OperatorProofs.BosonStep
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Exact expected matrix moments through the literal occupation matrices -/

namespace WignerDilation.OperatorProofs

open BigOperators Matrix MeasureTheory ProbabilityTheory BosonOccupation
open scoped Kronecker

noncomputable section

variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]

/-- The coordinate embedding of the vacuum copy of the original matrix space. -/
def bosonVacuum (p : ℕ) : Matrix (I × BosonOccupation ι p) I ℂ :=
  Matrix.of fun ix j => if ix.1 = j ∧ ix.2 = BosonOccupation.vacuum p then 1 else 0

theorem bosonEval_mul_vacuum (p : ℕ) (g : ι → ℝ) :
    bosonEval (I := I) p g * bosonVacuum (ι := ι) (I := I) p = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (j, BosonOccupation.vacuum p)]
  · simp [bosonEval, bosonVacuum, Matrix.one_apply]
  · rintro ⟨k, x⟩ _ h
    have h' : ¬ (k = j ∧ x = BosonOccupation.vacuum (ι := ι) p) := by
      rintro ⟨rfl, rfl⟩
      exact h rfl
    simp [bosonVacuum, h']
  · simp

/-- Successive exact steps starting at the vacuum in every original coordinate. -/
def bosonPower (C : Matrix I I ℂ) (B : ι → Matrix I I ℂ) :
    (p : ℕ) → Matrix (I × BosonOccupation ι p) I ℂ :=
  Nat.rec (motive := fun p => Matrix (I × BosonOccupation ι p) I ℂ) (bosonVacuum 0)
    (fun p prior => bosonStep C B p * prior)

@[simp] theorem bosonPower_zero (C : Matrix I I ℂ) (B : ι → Matrix I I ℂ) :
    bosonPower C B 0 = bosonVacuum 0 := rfl

@[simp] theorem bosonPower_succ (C : Matrix I I ℂ) (B : ι → Matrix I I ℂ) (p : ℕ) :
    bosonPower C B (p + 1) = bosonStep C B p * bosonPower C B p := rfl

/-- The same matrix power, computed by evaluation of the growing Hermite recurrence. -/
theorem boson_eval_power (C : Matrix I I ℂ) (B : ι → Matrix I I ℂ) (p : ℕ) (g : ι → ℝ) :
    bosonEval (I := I) p g * bosonPower C B p = (C + ∑ q, (g q : ℂ) • B q) ^ p := by
  induction p with
  | zero => simpa only [bosonPower_zero, pow_zero] using bosonEval_mul_vacuum (I := I) 0 g
  | succ p ih =>
    rw [bosonPower_succ, ← Matrix.mul_assoc, bosonEval_mul_bosonStep, Matrix.mul_assoc, ih,
      pow_succ']

private theorem boson_eval_entry {p : ℕ} (g : ι → ℝ)
    (P : Matrix (I × BosonOccupation ι p) I ℂ) (i j : I) :
    (bosonEval (I := I) p g * P) i j =
      ∑ x : BosonOccupation ι p, (bosonWave x g : ℂ) * P (i, x) j := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, bosonEval, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {G : ι → Ω → ℝ}

omit [DecidableEq ι] in
private theorem integrable_boson_mul (hg : ∀ q, HasLaw (G q) (gaussianReal 0 1) μ)
    {p : ℕ} (x : BosonOccupation ι p) (c : ℂ) :
    Integrable (fun ω => (bosonWave x (fun q => G q ω) : ℂ) * c) μ := by
  have h := integrable_bosonWave hg x
  have hc : Integrable (fun ω => (bosonWave x (fun q => G q ω) : ℂ)) μ :=
    Complex.ofRealCLM.integrable_comp h
  exact hc.mul_const c

/-- The expectation is the coefficient at the actual vacuum. -/
theorem integral_boson_pencil_entry (C : Matrix I I ℂ) (B : ι → Matrix I I ℂ)
    (hi : iIndepFun G μ) (hg : ∀ q, HasLaw (G q) (gaussianReal 0 1) μ) (p : ℕ) (i j : I) :
    (∫ ω, ((C + ∑ q, (G q ω : ℂ) • B q) ^ p) i j ∂μ) =
      bosonPower C B p (i, BosonOccupation.vacuum p) j := by
  simp_rw [← boson_eval_power C B p, boson_eval_entry]
  rw [integral_finsetSum _ fun x _ => integrable_boson_mul hg x _]
  rw [Finset.sum_eq_single (BosonOccupation.vacuum (ι := ι) p)]
  · rw [integral_mul_const, integral_complex_ofReal, integral_bosonWave hi hg]
    simp
  · intro x _ hx
    rw [integral_mul_const, integral_complex_ofReal, integral_bosonWave hi hg, if_neg hx]
    norm_num
  · simp

omit [DecidableEq ι] in
private theorem integrable_boson_pencil_entry (C : Matrix I I ℂ) (B : ι → Matrix I I ℂ)
    (hg : ∀ q, HasLaw (G q) (gaussianReal 0 1) μ) (p : ℕ) (i j : I) :
    Integrable (fun ω => ((C + ∑ q, (G q ω : ℂ) • B q) ^ p) i j) μ := by
  classical
  simp_rw [← boson_eval_power C B p, boson_eval_entry]
  exact integrable_finsetSum _ fun x _ => integrable_boson_mul hg x _

omit [DecidableEq ι] in
/-- Trace powers of the literal Gaussian affine matrix are integrable. -/
theorem integrable_boson_pencil_realTrace (C : Matrix I I ℂ) (B : ι → Matrix I I ℂ)
    (hg : ∀ q, HasLaw (G q) (gaussianReal 0 1) μ) (p : ℕ) :
    Integrable (fun ω => (Matrix.trace ((C + ∑ q, (G q ω : ℂ) • B q) ^ p)).re) μ := by
  exact (integrable_finsetSum Finset.univ fun i _ =>
    integrable_boson_pencil_entry C B hg p i i).re

/-- The real trace moment is the trace of the compression onto the original vacuum. -/
theorem integral_boson_pencil_realTrace (C : Matrix I I ℂ) (B : ι → Matrix I I ℂ)
    (hi : iIndepFun G μ) (hg : ∀ q, HasLaw (G q) (gaussianReal 0 1) μ) (p : ℕ) :
    (∫ ω, (Matrix.trace ((C + ∑ q, (G q ω : ℂ) • B q) ^ p)).re ∂μ) =
      (∑ i, bosonPower C B p (i, BosonOccupation.vacuum p) i).re := by
  have hgentry (i : I) := integrable_boson_pencil_entry C B hg p i i
  let f (ω : Ω) : ℂ := ∑ i, ((C + ∑ q, (G q ω : ℂ) • B q) ^ p) i i
  have hint : Integrable f μ := integrable_finsetSum Finset.univ fun i _ => hgentry i
  have heq := Complex.reCLM.integral_comp_comm hint
  change (∫ ω, (f ω).re ∂μ) = _
  change (∫ ω, (f ω).re ∂μ) = (∫ ω, f ω ∂μ).re at heq
  rw [heq]
  unfold f
  rw [integral_finsetSum _ fun i _ => hgentry i]
  simp_rw [integral_boson_pencil_entry C B hi hg]

end

end WignerDilation.OperatorProofs
