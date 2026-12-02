/-
The concrete model: `L²(ℝ)` with Lebesgue measure, translation `(U a f) y = f (a + y)` and the
restriction `Q f = 1_{[0, ∞)} f`. First part: the two operators and their pointwise forms.
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure

open MeasureTheory Filter Topology
open scoped ENNReal

namespace UnitaryDilation

noncomputable section

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The Hilbert space of the witness: `L²(ℝ)` with Lebesgue measure and scalars `𝕜`. -/
abbrev L2R : Type _ := Lp 𝕜 2 (volume : Measure ℝ)

/-- Multiplication by the indicator of a measurable set, on elements. -/
def indLp (S : Set ℝ) (hS : MeasurableSet S) (f : L2R 𝕜) : L2R 𝕜 :=
  ((Lp.memLp f).indicator hS).toLp _

theorem coeFn_indLp (S : Set ℝ) (hS : MeasurableSet S) (f : L2R 𝕜) :
    indLp 𝕜 S hS f =ᵐ[volume] S.indicator f :=
  MemLp.coeFn_toLp _

/-- Multiplication by the indicator of a measurable set, as a bounded operator. -/
def indL (S : Set ℝ) (hS : MeasurableSet S) : L2R 𝕜 →L[𝕜] L2R 𝕜 :=
  LinearMap.mkContinuous
    { toFun := indLp 𝕜 S hS
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [coeFn_indLp 𝕜 S hS (f + g), Lp.coeFn_add f g,
          Lp.coeFn_add (indLp 𝕜 S hS f) (indLp 𝕜 S hS g), coeFn_indLp 𝕜 S hS f,
          coeFn_indLp 𝕜 S hS g] with y h1 h2 h3 h4 h5
        rw [h1, h3, Pi.add_apply, h4, h5]
        by_cases hy : y ∈ S
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Set.indicator_of_mem hy, h2,
            Pi.add_apply]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy,
            add_zero]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [coeFn_indLp 𝕜 S hS (c • f), Lp.coeFn_smul c f,
          Lp.coeFn_smul c (indLp 𝕜 S hS f), coeFn_indLp 𝕜 S hS f] with y h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h4]
        by_cases hy : y ∈ S
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, h2, Pi.smul_apply]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, smul_zero] }
    1 (fun f => by
      rw [one_mul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [coeFn_indLp 𝕜 S hS f] with y h1
      change ‖(indLp 𝕜 S hS f : ℝ → 𝕜) y‖ ≤ ‖f y‖
      rw [h1]
      by_cases hy : y ∈ S <;> simp [Set.indicator, hy])

theorem coeFn_indL (S : Set ℝ) (hS : MeasurableSet S) (f : L2R 𝕜) :
    indL 𝕜 S hS f =ᵐ[volume] S.indicator f :=
  coeFn_indLp 𝕜 S hS f

/-- Translation `(U a f) y = f (a + y)`, as a bounded operator. -/
def transL (a : ℝ) : L2R 𝕜 →L[𝕜] L2R 𝕜 :=
  (Lp.compMeasurePreservingₗᵢ 𝕜 (fun y : ℝ => a + y)
    (measurePreserving_add_left volume a)).toContinuousLinearMap

theorem transL_apply (a : ℝ) (f : L2R 𝕜) :
    transL 𝕜 a f =
      Lp.compMeasurePreserving (fun y : ℝ => a + y) (measurePreserving_add_left volume a) f :=
  rfl

theorem coeFn_transL (a : ℝ) (f : L2R 𝕜) :
    transL 𝕜 a f =ᵐ[volume] fun y => f (a + y) :=
  Lp.coeFn_compMeasurePreserving f _

theorem norm_transL (a : ℝ) (f : L2R 𝕜) : ‖transL 𝕜 a f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f _

omit [RCLike 𝕜] in
/-- An almost everywhere identity survives translation of the argument. -/
theorem ae_comp_add (a : ℝ) {g g' : ℝ → 𝕜} (h : g =ᵐ[volume] g') :
    (fun y => g (a + y)) =ᵐ[volume] fun y => g' (a + y) :=
  (measurePreserving_add_left volume a).quasiMeasurePreserving.ae_eq_comp h

/-- Pointwise form of translation after an almost everywhere identification of the argument. -/
theorem coeFn_transL_of_ae (a : ℝ) (f : L2R 𝕜) {g : ℝ → 𝕜} (h : f =ᵐ[volume] g) :
    transL 𝕜 a f =ᵐ[volume] fun y => g (a + y) :=
  (coeFn_transL 𝕜 a f).trans (ae_comp_add 𝕜 a h)

/-- Pointwise form of the restriction after an almost everywhere identification of the argument. -/
theorem coeFn_indL_of_ae (S : Set ℝ) (hS : MeasurableSet S) (f : L2R 𝕜) {g : ℝ → 𝕜}
    (h : f =ᵐ[volume] g) : indL 𝕜 S hS f =ᵐ[volume] S.indicator g := by
  filter_upwards [coeFn_indL 𝕜 S hS f, h] with y h1 h2
  rw [h1]
  by_cases hy : y ∈ S <;> simp [Set.indicator, hy, h2]

end

end UnitaryDilation
