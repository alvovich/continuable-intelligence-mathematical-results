import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Radon–Nikodym representation for finite-dimensional vector measures -/

open MeasureTheory Set
open scoped ENNReal

namespace ExactAtomicMasses

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A finite-dimensional vector measure absolutely continuous with respect to a finite
positive measure has one integrable density. -/
theorem exists_vectorMeasure_density (W : VectorMeasure X E) (ν : Measure X)
    [IsFiniteMeasure ν] (hW : W ≪ᵥ ν.toENNRealVectorMeasure) :
    ∃ f : X → E, Integrable f ν ∧ ν.withDensityᵥ f = W := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let coord (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  let m (i : Fin (Module.finrank ℝ E)) : SignedMeasure X :=
    W.mapRange (coord i).toAddMonoidHom (coord i).continuous
  let g (i : Fin (Module.finrank ℝ E)) := (m i).rnDeriv ν
  have hg (i : Fin (Module.finrank ℝ E)) : Integrable (g i) ν :=
    SignedMeasure.integrable_rnDeriv _ _
  let f : X → E := fun x => e.symm (fun i => g i x)
  have hf : Integrable f ν :=
    e.symm.toContinuousLinearMap.integrable_comp (integrable_pi_iff.mpr hg)
  refine ⟨f, hf, ?_⟩
  ext s hs
  rw [withDensityᵥ_apply hf hs]
  apply e.injective
  funext i
  change coord i (∫ x in s, f x ∂ν) = _
  rw [← (coord i).integral_comp_comm hf.integrableOn]
  have hmi : m i ≪ᵥ ν.toENNRealVectorMeasure := by
    intro t ht
    change coord i (W t) = 0
    rw [hW ht, map_zero]
  have hr := congrArg (fun z : SignedMeasure X => z s)
    ((m i).withDensityᵥ_rnDeriv_eq ν hmi)
  rw [withDensityᵥ_apply (hg i) hs] at hr
  change _ = coord i (W s) at hr
  have he (x : X) : coord i (f x) = g i x :=
    congrFun (e.apply_symm_apply (fun j => g j x)) i
  change (∫ x in s, coord i (f x) ∂ν) = coord i (W s)
  simpa only [he] using hr

end ExactAtomicMasses
