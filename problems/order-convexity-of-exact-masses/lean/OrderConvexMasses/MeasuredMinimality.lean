import OrderConvexMasses.MeasuredMasses
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Exact measured-space minimality in all three coordinates -/

namespace OrderConvexMasses

open Matrix MeasureTheory Set
open MatrixMeasureSupport
open ExactAtomicMasses
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] ResolventParameters.matrixRealNormedSpace

variable {X n ι : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype n] [DecidableEq n]

private abbrev Mat (n : Type*) := Matrix n n ℂ

omit [MeasurableSingletonClass X] in
/-- Convexity holds for actual measures and the original contraction integrability. -/
theorem measuredMass_convex (H : ι → X → Mat n) (y : ι → ℝ) (x : X) :
    Convex ℝ (MeasuredMass H y x) := by
  rintro A ⟨U,hU,hA⟩ B ⟨V,hV,hB⟩ a b ha hb hab
  have hy : a • y + b • y = y := by rw [← add_smul,hab,one_smul]
  refine ⟨a • U + b • V,hy ▸ (representsMeasured_add
    (representsMeasured_smul hU ha) (representsMeasured_smul hV hb)),?_⟩
  change a • U {x} + b • V {x} = _
  rw [hA,hB]

private theorem measuredMass_nonneg {H : ι → X → Mat n} {y : ι → ℝ} {x : X} {A : Mat n}
    (h : A ∈ MeasuredMass H y x) : 0 ≤ A := by
  obtain ⟨W,hW,rfl⟩ := h
  obtain ⟨hp,_⟩ := hW
  exact (hp _ (measurableSet_singleton _)).nonneg

private theorem scalar_budget_inj_hermitian {A B : Mat (Fin 1)}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : budget A = budget B) : A = B := by
  ext i j
  fin_cases i
  fin_cases j
  change A 0 0 = B 0 0
  rw [← hA.coe_re_apply_self (0 : Fin 1), ← hB.coe_re_apply_self (0 : Fin 1)]
  simpa [budget,Matrix.trace,Fin.sum_univ_one] using h

/-- One-dimensional matrix masses are order convex on every measured site space. -/
theorem scalar_measured_orderConvex (H : ι → X → Mat (Fin 1)) (y : ι → ℝ) (x : X) :
    OrderConvex (MeasuredMass H y x) := by
  let M := MeasuredMass H y x
  have hconv : Convex ℝ (budget '' M) :=
    (measuredMass_convex H y x).linear_image
      (Complex.reCLM.toLinearMap.comp (Matrix.traceLinearMap (Fin 1) ℝ ℂ))
  intro A B C hA hB hAC hCB
  have hmid : budget C ∈ budget '' M :=
    scalar_interval hconv ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩ (budget_mono hAC) (budget_mono hCB)
  obtain ⟨C',hC',hC⟩ := hmid
  have hEq := scalar_budget_inj_hermitian (measuredMass_nonneg hC').posSemidef.isHermitian
    ((measuredMass_nonneg hA).trans hAC).posSemidef.isHermitian hC
  exact hEq ▸ hC'

omit [MeasurableSingletonClass X] in
private theorem measured_data_unique {H : ι → X → Mat n} {y z : ι → ℝ}
    {W : VectorMeasure X (Mat n)}
    (hy : RepresentsMeasured H y W) (hz : RepresentsMeasured H z W) : y = z := by
  obtain ⟨hp,f,hf,hWf,hy⟩ := hy
  obtain ⟨hq,g,hg,hWg,hz⟩ := hz
  funext i
  exact (hy i).2.symm.trans ((traceTest_reference_independent (H i) hf hg
    (hWf.trans hWg.symm)).2.trans (hz i).2)

/-- A single measured site with one positive definite test admits no distinct comparable masses. -/
theorem oneMeasuredSite_orderConvex [Subsingleton X] {H : ι → X → Mat n} {y : ι → ℝ}
    (x : X) (i : ι) (hH : (H i x).PosDef) : OrderConvex (MeasuredMass H y x) := by
  apply level_orderConvex_of_posDef hH (y i)
  intro A hA
  have hApos := measuredMass_nonneg hA
  obtain ⟨W,hW,hWA⟩ := hA
  have hAtom : W = VectorMeasure.dirac x A := by
    have hUniv : ({x} : Set X) = Set.univ := by ext z; simp [Subsingleton.elim z x]
    rw [← hWA, ← VectorMeasure.restrict_singleton, hUniv, VectorMeasure.restrict_univ]
  have hdatum := measured_data_unique
    (hAtom ▸ hW) (representsMeasured_atom H x hApos)
  exact (congrFun hdatum i).symm

/-- Exact masses for a real linear subspace of test functions and its given linear functional. -/
def LinearMeasuredMass (E : Submodule ℝ (X → Mat n)) (Λ : E →ₗ[ℝ] ℝ) (x : X) :
    Set (Mat n) :=
  MeasuredMass (fun F : E => F.val) (fun F => Λ F) x

omit [MeasurableSpace X] [MeasurableSingletonClass X] [DecidableEq n] in
private theorem traceTest_scale_left (F f : X → Mat n) (r : ℝ) :
    traceTest (r • F) f = r • traceTest F f := by
  funext x
  change pair (r • F x) (f x) = r * pair (F x) (f x)
  have hcomm (A B : Mat n) : pair A B = pair B A := by unfold pair; rw [trace_mul_comm]
  rw [hcomm (r • F x), pair_smul, hcomm (f x)]

set_option maxHeartbeats 1000000 in
-- The linear subspace is transported to the actual single-generator measured problem.
theorem oneDimensional_measured_orderConvex (E : Submodule ℝ (X → Mat n))
    (Λ : E →ₗ[ℝ] ℝ) (x₀ : X) (dim : Module.finrank ℝ E = 1) (H : E)
    (hH : ∀ x, (H.val x).PosDef) (a : n) :
    OrderConvex (LinearMeasuredMass E Λ x₀) := by
  classical
  by_cases hX : Subsingleton X
  · let := hX
    exact oneMeasuredSite_orderConvex x₀ H (hH x₀)
  have hx : ∃ x₁, x₁ ≠ x₀ := by
    by_contra! h
    exact hX ⟨fun u v => (h u).trans (h v).symm⟩
  obtain ⟨x₁,hx⟩ := hx
  have hI : (1 : Mat n) ≠ 0 := by
    intro hz
    simpa using congrArg (fun A : Mat n => A a a) hz
  have hpair := pair_pos_of_posDef (hH x₁) Matrix.PosSemidef.one.nonneg hI
  have hH0 : H.val ≠ 0 := by
    intro hz
    change 0 < pair (H.val x₁) 1 at hpair
    rw [hz] at hpair
    simp [pair] at hpair
  have hSpan := eq_span_singleton_of_mem_of_finrank_eq_one dim H.property hH0
  have hEquiv (W : VectorMeasure X (Mat n)) :
      RepresentsMeasured (fun F : E => F.val) (fun F => Λ F) W ↔
        RepresentsMeasured (fun _ : Unit => H.val) (fun _ => Λ H) W := by
    constructor
    · rintro ⟨hp,f,hf,hw,h⟩
      exact ⟨hp,f,hf,hw,fun _ => h H⟩
    · rintro ⟨hp,f,hf,hw,h⟩
      refine ⟨hp,f,hf,hw,fun F => ?_⟩
      have hF : F.val ∈ ℝ ∙ H.val := by rw [← hSpan]; exact F.property
      obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hF
      have hr' : r • H = F := Subtype.ext hr
      change Integrable (traceTest F.val f) (matrixTraceMeasure W hp) ∧
        (∫ x, traceTest F.val f x ∂matrixTraceMeasure W hp) = Λ F
      rw [← hr, traceTest_scale_left, ← hr', map_smul]
      refine ⟨(h ()).1.smul r, ?_⟩
      change (∫ x, r • traceTest H.val f x ∂matrixTraceMeasure W hp) = r • Λ H
      rw [integral_smul, (h ()).2]
  have hSet : LinearMeasuredMass E Λ x₀ =
      MeasuredMass (fun _ : Unit => H.val) (fun _ => Λ H) x₀ := by
    ext A
    exact exists_congr fun W => and_congr_left fun _ => hEquiv W
  rw [hSet]
  exact oneMeasuredTest_orderConvex (fun x => (hH x).posSemidef) hx
    Matrix.PosSemidef.one.nonneg hpair (Λ H)

end OrderConvexMasses
