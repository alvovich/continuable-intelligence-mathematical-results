import WignerDilation.OperatorProofs.BosonOccupations
import WignerDilation.OperatorProofs.NormalizedHermite
import WignerDilation.OperatorProofs.GUETraceIntegrable

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Actual Gaussian evaluation of the finite boson states -/

namespace WignerDilation.OperatorProofs

open BigOperators MeasureTheory ProbabilityTheory Polynomial BosonOccupation Matrix
open scoped Polynomial ENNReal

noncomputable section

variable {ι : Type*} [Fintype ι] {p : ℕ}

/-- The product wavefunction corresponding to a concrete occupation state. -/
def bosonWave (x : BosonOccupation ι p) (g : ι → ℝ) : ℝ :=
  ∏ q, normalizedHermite (x q) (g q)

@[simp] theorem bosonWave_widen (x : BosonOccupation ι p) (g : ι → ℝ) :
    bosonWave x.widen g = bosonWave x g := rfl

@[simp] theorem bosonWave_vacuum (g : ι → ℝ) :
    bosonWave (BosonOccupation.vacuum (ι := ι) p) g = 1 := by
  simp [bosonWave]

/-- Literal multiplication of a product Hermite state by a Gaussian coordinate. -/
theorem bosonWave_mul [DecidableEq ι] (x : BosonOccupation ι p) (q : ι) (g : ι → ℝ) :
    g q * bosonWave x g = Real.sqrt (x q + 1) * bosonWave (x.raise q) g +
      Real.sqrt (x q) * bosonWave (x.lower q) g := by
  let rest := ∏ k ∈ Finset.univ.erase q, normalizedHermite (x k) (g k)
  have decomp (y : BosonOccupation ι (p + 1)) (hy : ∀ k ≠ q, y k = x k) :
      bosonWave y g = normalizedHermite (y q) (g q) * rest := by
    unfold bosonWave
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by rw [hy k (Finset.mem_erase.mp hk).1]
  rw [← bosonWave_widen, decomp x.widen (fun _ _ => rfl),
    decomp (x.raise q) (fun _ h => raise_other h x),
    decomp (x.lower q) (fun _ h => lower_other h x), widen_apply, raise_self, lower_self,
    ← mul_assoc, normalizedHermite_mul]
  ring

/-- The integral of a product wavefunction is the concrete vacuum indicator. -/
theorem integral_bosonWave [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : ι → Ω → ℝ} (hi : iIndepFun G μ) (hg : ∀ q, HasLaw (G q) (gaussianReal 0 1) μ)
    (x : BosonOccupation ι p) :
    (∫ ω, bosonWave x (fun q => G q ω) ∂μ) = if x = BosonOccupation.vacuum p then 1 else 0 := by
  have heq : x.val = 0 ↔ x = BosonOccupation.vacuum p :=
    ⟨fun h => Subtype.ext (show x.val = (BosonOccupation.vacuum p).val from h),
      congrArg Subtype.val⟩
  simpa only [bosonWave, heq] using integral_normalizedHermite_product hi hg x.val

private theorem allMemLp_gaussianPolynomial {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {G : Ω → ℝ} (hg : HasLaw G (gaussianReal 0 1) μ)
    (f : ℝ[X]) (q : ℝ≥0∞) (hq : q ≠ ⊤) : MemLp (fun ω => f.eval (G ω)) q μ := by
  have hpow (n : ℕ) : ∀ (q : ℝ≥0∞), q ≠ ⊤ → MemLp (fun ω => G ω ^ n) q μ := by
    induction n with
    | zero =>
      intro q _
      simpa only [pow_zero] using memLp_const (μ := μ) (p := q) (1 : ℝ)
    | succ n ih =>
      intro q hq
      simp_rw [pow_succ]
      exact memLp_mul_all_finite_exponents ih (fun _ h => hg.hasGaussianLaw.memLp h) q hq
  induction f using Polynomial.induction_on' with
  | add A B hA hB =>
    have heq : (fun ω => (A + B).eval (G ω)) =
        (fun ω => A.eval (G ω)) + (fun ω => B.eval (G ω)) := funext fun _ => eval_add
    rw [heq]
    exact hA.add hB
  | monomial n a => simpa only [eval_monomial] using (hpow n q hq).const_mul a

/-- All finite product wavefunctions are integrable for the actual Gaussian laws. -/
theorem integrable_bosonWave {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {G : ι → Ω → ℝ} (hg : ∀ q, HasLaw (G q) (gaussianReal 0 1) μ)
    (x : BosonOccupation ι p) : Integrable (fun ω => bosonWave x (fun q => G q ω)) μ := by
  classical
  have hcoord (i : ι) (q : ℝ≥0∞) (hq : q ≠ ⊤) :
      MemLp (fun ω => normalizedHermite (x i) (G i ω)) q μ := by
    unfold normalizedHermite
    simpa only [div_eq_mul_inv] using
      (allMemLp_gaussianPolynomial (hg i) (gaussianHermite (x i)) q hq).mul_const _
  have hprod (s : Finset ι) (q : ℝ≥0∞) (hq : q ≠ ⊤) :
      MemLp (fun ω => ∏ i ∈ s, normalizedHermite (x i) (G i ω)) q μ := by
    induction s using Finset.induction_on generalizing q with
    | empty => simpa only [Finset.prod_empty] using memLp_const (μ := μ) (p := q) (1 : ℝ)
    | insert i s hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact memLp_mul_all_finite_exponents (hcoord i) ih q hq
  exact (hprod Finset.univ 1 ENNReal.one_ne_top).integrable le_rfl

end

end WignerDilation.OperatorProofs
