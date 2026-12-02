import OrderConvexMasses.MeasuredMinimality
import OrderConvexMasses.ExactDecision
import OrderConvexMasses.FiniteMeasure
import OrderConvexMasses.Example

/-! # The original measurable minimal dimensions and the exact measured counterexample -/

namespace OrderConvexMasses

open Matrix MeasureTheory Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- Failure with a positive test forces at least two matrix rows, sites, and independent tests. -/
theorem measured_orderConvex_minimality {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {q : ℕ} (hq : 0 < q)
    (E : Submodule ℝ (X → Matrix (Fin q) (Fin q) ℂ)) [FiniteDimensional ℝ E]
    (Λ : E →ₗ[ℝ] ℝ) (x₀ : X) (H : E) (hH : ∀ x, (H.val x).PosDef)
    (hf : ¬ OrderConvex (LinearMeasuredMass E Λ x₀)) :
    2 ≤ q ∧ (∃ x : X, x ≠ x₀) ∧ 2 ≤ Module.finrank ℝ E := by
  classical
  let i : Fin q := ⟨0,hq⟩
  have hI : (1 : Matrix (Fin q) (Fin q) ℂ) ≠ 0 := by
    intro he
    simpa using congrArg (fun A : Matrix (Fin q) (Fin q) ℂ => A i i) he
  have hp := pair_pos_of_posDef (hH x₀) Matrix.PosSemidef.one.nonneg hI
  have hn : H ≠ 0 := by
    intro he
    rw [he] at hp
    change 0 < pair 0 (1 : Matrix (Fin q) (Fin q) ℂ) at hp
    simp [pair] at hp
  have hd : 0 < Module.finrank ℝ E := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨H, hn⟩
  refine ⟨?_,?_,?_⟩
  · by_contra! hl
    have hq1 : q = 1 := by omega
    subst q
    exact hf (scalar_measured_orderConvex _ _ _)
  · by_contra! hx
    let : Subsingleton X := ⟨fun x y => (hx x).trans (hx y).symm⟩
    exact hf (oneMeasuredSite_orderConvex x₀ H (hH x₀))
  · by_contra! h
    have he : Module.finrank ℝ E = 1 := by omega
    exact hf (oneDimensional_measured_orderConvex E Λ x₀ he H hH i)

noncomputable def counterexampleTests : Fin 2 → Fin 2 → Mass := ![![1, 1], ![signedTest, 0]]

/-- The two-site exact mass set carries the already-proved minimal example on actual measures. -/
theorem measured_counterexample_exact [MeasurableSpace (Fin 2)] [MeasurableSingletonClass (Fin 2)] :
    MeasuredMass counterexampleTests (![2,0] : Fin 2 → ℝ) 0 = TwoSite signedTest 2 0 := by
  rw [finite_measuredMass_eq_massSet, twoSite_eq_massSet]
  rfl

theorem measured_counterexample_fails [MeasurableSpace (Fin 2)] [MeasurableSingletonClass (Fin 2)] :
    ¬ OrderConvex (MeasuredMass counterexampleTests (![2,0] : Fin 2 → ℝ) 0) := by
  rw [measured_counterexample_exact]
  exact minimal_example_failure


open OrderConvexMasses.Syntax in
/-- The executable decision applies to the original measured mass set at finitely many sites. -/
theorem exists_algebraic_measured_orderConvex_decision {k s q : ℕ}
    [MeasurableSpace (Fin s)] [MeasurableSingletonClass (Fin s)]
    (F : Fin k → Fin s → Matrix (Fin q) (Fin q) ℂ) (y : Fin k → ℝ) (i₀ : Fin s)
    (hre : ∀ j i a b, IsAlgebraic ℚ (F j i a b).re)
    (him : ∀ j i a b, IsAlgebraic ℚ (F j i a b).im) (hy : ∀ j, IsAlgebraic ℚ (y j)) :
    ∃ c : ExactInput k s q, inputTests c = F ∧ inputValues c = y ∧
      (decideOrderConvex c i₀ = true ↔ OrderConvex (MeasuredMass F y i₀)) := by
  rw [finite_measuredMass_eq_massSet]
  exact exists_algebraic_orderConvex_decision F y i₀ hre him hy

end OrderConvexMasses
