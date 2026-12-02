import Isoholonomic.Frames.ExactMinimum.ControlMultiplier
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! Normal and abnormal \(L^2\) stationarity for endpoint derivatives
represented by a continuous covector field. -/

namespace Isoholonomic.ControlStationarity

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

variable {K E Y : Type*}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [SecondCountableTopology K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] {μ : Measure K} [IsFiniteMeasure μ]

/-- A normal multiplier gives the continuous representative of the control.
An abnormal multiplier has vanishing transported horizontal coordinates. -/
theorem ae_normal_or_abnormal {endpoint : Lp E 2 μ → Y} {u : Lp E 2 μ}
    {D : Lp E 2 μ →L[ℝ] Y}
    (kernel : Y → C(K, E))
    (hD : HasStrictFDerivAt endpoint D u)
    (hmin : IsLocalMinOn (fun v : Lp E 2 μ => ‖v‖ ^ 2) {v | endpoint v = endpoint u} u)
    (hPair : ∀ z h, ⟪z, D h⟫ = ∫ t, ⟪kernel z t, h t⟫ ∂μ) :
    (∃ z, ⇑u =ᵐ[μ] ⇑(kernel z)) ∨
      (∃ z, z ≠ 0 ∧ ⇑(kernel z) =ᵐ[μ] fun _ => 0) := by
  let k (z : Y) := ContinuousMap.toLp 2 μ ℝ (kernel z)
  have hk (z : Y) : ⇑(k z) =ᵐ[μ] ⇑(kernel z) :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (kernel z)
  have hpair (z : Y) (h : Lp E 2 μ) : ⟪k z, h⟫ = ⟪z, D h⟫ := by
    rw [hPair, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hk z] with t ht
    rw [ht]
  rcases Isoholonomic.ControlMultiplier.normal_or_abnormal hD hmin with h | h
  · obtain ⟨z, hz⟩ := h
    have heq : k z = u := by
      apply ext_inner_right ℝ
      intro h
      exact (hpair z h).trans (hz h)
    exact Or.inl ⟨z, heq ▸ hk z⟩
  · obtain ⟨z, hnz, hz⟩ := h
    have hzero : k z = 0 := by
      apply ext_inner_right ℝ
      intro h
      rw [hpair, hz, inner_zero_left]
    exact Or.inr ⟨z, hnz, (hk z).symm.trans (hzero ▸ Lp.coeFn_zero E 2 μ)⟩

end Isoholonomic.ControlStationarity

#print axioms Isoholonomic.ControlStationarity.ae_normal_or_abnormal
