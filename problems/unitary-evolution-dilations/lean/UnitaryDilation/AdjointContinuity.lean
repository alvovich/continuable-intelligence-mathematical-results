import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Order.Basic

open ContinuousLinearMap

namespace UnitaryDilation

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] [CompleteSpace H']

/-- For a family of unitaries that is strongly continuous on a set, the family of
adjoints is strongly continuous on the same set. -/
theorem adjoint_stronglyContinuousOn_of_unitary_on {X : Type*} [TopologicalSpace X]
    (I : Set X) (V : X → H' →L[𝕜] H')
    (hU : ∀ s ∈ I, V s ∈ unitary (H' →L[𝕜] H'))
    (hV : ∀ x : H', ContinuousOn (fun s => V s x) I) (x : H') :
    ContinuousOn (fun s => (V s).adjoint x) I := by
  intro s0 hs0
  set y : H' := (V s0).adjoint x with hy
  have hN1 : V s0 y = x := by
    have h := Unitary.mul_star_self_of_mem (hU s0 hs0)
    have h2 := congrArg (fun A : H' →L[𝕜] H' => A x) h
    simpa [star_eq_adjoint, hy] using h2
  have hN5 : Filter.Tendsto (fun s => V s0 y - V s y) (nhdsWithin s0 I) (nhds 0) := by
    have h := (hV y s0 hs0).tendsto
    have h2 := (tendsto_const_nhds (x := V s0 y)).sub h
    simpa using h2
  have hEq : ∀ s ∈ I, ‖(V s).adjoint x - (V s0).adjoint x‖ = ‖V s0 y - V s y‖ := by
    intro s hs
    have hu := hU s hs
    have hiso : ∀ z : H', ‖V s z‖ = ‖z‖ := fun z => norm_map_of_mem_unitary hu z
    have hVV : V s ((V s).adjoint x) = x := by
      have h := Unitary.mul_star_self_of_mem hu
      have h2 := congrArg (fun A : H' →L[𝕜] H' => A x) h
      simpa [star_eq_adjoint] using h2
    rw [← hiso ((V s).adjoint x - (V s0).adjoint x), map_sub, hVV, ← hy, hN1]
  have hnorm : Filter.Tendsto (fun s => ‖(V s).adjoint x - (V s0).adjoint x‖)
      (nhdsWithin s0 I) (nhds 0) := by
    have h := tendsto_norm_zero.comp hN5
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [Function.comp, hEq s hs]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- The real-parameter specialization of strong adjoint continuity for unitaries. -/
theorem adjoint_stronglyContinuousOn_of_unitary (I : Set ℝ) (V : ℝ → H' →L[𝕜] H')
    (hU : ∀ s ∈ I, V s ∈ unitary (H' →L[𝕜] H'))
    (hV : ∀ x : H', ContinuousOn (fun s => V s x) I) (x : H') :
    ContinuousOn (fun s => (V s).adjoint x) I :=
  adjoint_stronglyContinuousOn_of_unitary_on I V hU hV x

/-- For all Hilbert spaces `H`, `H'`, every `c > 0`, every family `V s` of unitaries
on `H'`, `s ∈ [0, c]`, such that `s ↦ V s x` is norm continuous on `[0, c]` for every `x`, and
every bounded `r : H → H'`: with `A s := r† ∘ V s ∘ r`, the map `s ↦ (A s)† v` is norm continuous
on `[0, c]` for every `v : H`. -/
theorem lemma_N (c : ℝ) (_hc : 0 < c) (V : ℝ → H' →L[𝕜] H')
    (hU : ∀ s ∈ Set.Icc 0 c, V s ∈ unitary (H' →L[𝕜] H'))
    (hV : ∀ x : H', ContinuousOn (fun s => V s x) (Set.Icc 0 c))
    (r : H →L[𝕜] H') (v : H) :
    ContinuousOn (fun s => (r.adjoint ∘L V s ∘L r).adjoint v) (Set.Icc 0 c) := by
  have h := adjoint_stronglyContinuousOn_of_unitary (Set.Icc 0 c) V hU hV (r v)
  have h2 : ContinuousOn (fun s => r.adjoint ((V s).adjoint (r v))) (Set.Icc 0 c) :=
    r.adjoint.continuous.comp_continuousOn h
  refine h2.congr ?_
  intro s _
  simp [adjoint_comp]

end UnitaryDilation

/-! Strong continuity of adjoints of unitary dilations. -/
