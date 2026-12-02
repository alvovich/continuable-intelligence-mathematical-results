import UnitaryDilation.Criterion

open ContinuousLinearMap

namespace UnitaryDilation

universe u v
variable {𝕜 : Type v} [RCLike 𝕜]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- For a strongly continuous contractive evolution, joint strong continuity of the adjoints
is equivalent to the existence of a strongly continuous unitary dilation. -/
theorem hasUnitaryDilation_iff_jointAdjointContinuity {b : ℝ}
    {T : ℝ → ℝ → H →L[𝕜] H} (hT : IsEvolutionFamily b T) (hC : IsContractiveOn b T) :
    HasUnitaryDilation.{max u v} b T ↔
      ∀ x : H, ContinuousOn (fun p : ℝ × ℝ => (T p.1 p.2).adjoint x) (Delta b) := by
  constructor
  · rintro ⟨K, _, _, _, r, U, hU, hUn, hdil⟩ x
    let R := r.toContinuousLinearMap
    have ha := adjoint_stronglyContinuousOn_of_unitary_on (Delta b)
      (fun p : ℝ × ℝ => U p.1 p.2) hUn hU.sot (R x)
    refine (R.adjoint.continuous.comp_continuousOn ha).congr ?_
    intro p hp
    change (T p.1 p.2).adjoint x = R.adjoint ((U p.1 p.2).adjoint (R x))
    rw [hdil p hp]
    simp [R, adjoint_comp]
  · intro h
    apply (hasUnitaryDilation_iff_continuousAdjointSlices hT hC).mpr
    intro c _ hcb x
    have hpair : Continuous (fun s : ℝ => (c, s)) := continuous_const.prodMk continuous_id
    have hmem : Set.MapsTo (fun s : ℝ => (c, s)) (Set.Icc 0 c) (Delta b) :=
      fun _ hs => ⟨hs.1, hs.2, hcb⟩
    have hcomp : ContinuousOn
        ((fun p : ℝ × ℝ => (T p.1 p.2).adjoint x) ∘ (fun s : ℝ => (c, s)))
        (Set.Icc 0 c) := (h x).comp hpair.continuousOn hmem
    exact hcomp

end UnitaryDilation
