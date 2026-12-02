import LowRankFiltering.GaussianSourceSpan
import Mathlib.Data.Finset.Preimage

/-! # Joint Gaussianity of the independent source processes in the original model -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter ContinuousLinearMap
open scoped ProbabilityTheory ENNReal NNReal Topology InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {ι : Type*} [Finite ι] {S : ι → Type*}

theorem independent_gaussian_processes_joint
    (X : ∀ i, S i → Ω → ℝ)
    (hG : ∀ i, IsGaussianProcess (X i) P)
    (hI : iIndepFun (fun i ω s => X i s ω) P) :
    IsGaussianProcess (fun (p : Σ i, S i) ω => X p.1 p.2 ω) P := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  constructor
  intro I
  let J (i : ι) := I.preimage (Sigma.mk i) (by
    intro x _ y _ h
    exact eq_of_heq (Sigma.mk.inj h).2)
  let V (i : ι) (ω : Ω) (s : J i) := X i s.val ω
  have h₁ (i : ι) : HasGaussianLaw (V i) P := (hG i).hasGaussianLaw (J i)
  have h₂ : iIndepFun V P := by
    apply hI.comp (fun i (z : S i → ℝ) (s : J i) => z s.val)
    intro i
    exact measurable_pi_lambda _ (fun s => measurable_pi_apply s.val)
  let L : ((i : ι) → J i → ℝ) →L[ℝ] (I → ℝ) :=
    { toFun := fun v p => v p.val.1 ⟨p.val.2,Finset.mem_preimage.mpr p.property⟩
      map_add' := fun a b => rfl
      map_smul' := fun a b => rfl }
  exact (h₂.hasGaussianLaw h₁).map L

end LowRankFiltering
