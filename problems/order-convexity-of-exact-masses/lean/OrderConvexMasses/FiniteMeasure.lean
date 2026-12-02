import OrderConvexMasses.MeasuredMasses

/-! # Finite measured mass sets coincide with the original matrix and Gram models -/

namespace OrderConvexMasses

open Matrix MeasureTheory Set
open MatrixMeasureSupport
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] ResolventParameters.matrixRealNormedSpace

variable {X n ι : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype X] [Fintype n] [DecidableEq n]

private abbrev Mat (n : Type*) := Matrix n n ℂ

omit [Fintype n] [DecidableEq n] in
private theorem finite_atomic_measure (W : VectorMeasure X (Mat n)) :
    W = ∑ x : X, VectorMeasure.dirac x (W {x}) := by
  classical
  ext1 s hs
  simp only [FunLike.coe_sum, Finset.sum_apply]
  let b := Finset.univ.filter (· ∈ s)
  have hb : (⋃ x ∈ b, ({x} : Set X)) = s := by
    ext x
    simp [b]
  calc
    W s = ∑ x ∈ b, W {x} := by
      rw [← hb]
      apply VectorMeasure.of_biUnion_finset
      · intro x _ y _ hxy
        exact Set.disjoint_singleton.mpr hxy
      · intro x _
        exact measurableSet_singleton x
    _ = ∑ x : X, VectorMeasure.dirac x (W {x}) s := by
      unfold b
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases he : x ∈ s
      · rw [if_pos he, VectorMeasure.dirac_apply_of_mem hs he]
      · rw [if_neg he, VectorMeasure.dirac_apply_of_notMem he]

omit [Fintype X] in
private theorem representsMeasured_sum_ats (H : ι → X → Mat n) (A : X → Mat n)
    (hA : ∀ x, 0 ≤ A x) (b : Finset X) :
    RepresentsMeasured H (fun j => ∑ x ∈ b, pair (H j x) (A x))
      (∑ x ∈ b, VectorMeasure.dirac x (A x)) := by
  classical
  induction b using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply representsMeasured_of_density H (fun _ => 0) 0
      (fun s _ => Matrix.PosSemidef.zero (n := n) (R := ℂ))
      (σ := (0 : Measure X)) (f := fun _ => 0) (integrable_zero _ _ _)
    · exact withDensityᵥ_zero
    · intro i
      simp
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact representsMeasured_add (representsMeasured_atom H k (hA k)) ih

/-- The moments of an actual measure on a finite enumerated space are exactly the listed sums. -/
theorem finite_measure_represents_iff {k : Type*}
    (H : k → X → Mat n) (y : k → ℝ) (W : VectorMeasure X (Mat n)) :
    RepresentsMeasured H y W ↔ Represents H y (fun x => W {x}) := by
  constructor
  · intro h
    have hp (x : X) : 0 ≤ W {x} := by
      obtain ⟨hp,_⟩ := h
      exact (hp _ (measurableSet_singleton x)).nonneg
    have hA := representsMeasured_sum_ats H (fun x => W {x}) hp Finset.univ
    rw [← finite_atomic_measure] at hA
    obtain ⟨hW,f,hf,hfd,hy⟩ := h
    obtain ⟨hW',g,hg,hgd,hz⟩ := hA
    refine ⟨hp,fun j => ?_⟩
    have hI := traceTest_reference_independent (H j) hg hf (hgd.trans hfd.symm)
    exact (hz j).2.symm.trans (hI.2.trans (hy j).2)
  · rintro ⟨hp,hy⟩
    have hA := representsMeasured_sum_ats H (fun x => W {x}) hp Finset.univ
    have hY : (fun j => ∑ x : X, pair (H j x) (W {x})) = y := funext hy
    rwa [hY, ← finite_atomic_measure] at hA

/-- Every finite tuple of positive masses gives the actual finite representing measure. -/
theorem finite_measuredMass_eq_massSet {k : Type*}
    (H : k → X → Mat n) (y : k → ℝ) (x₀ : X) : MeasuredMass H y x₀ = massSet H y x₀ := by
  classical
  ext A
  constructor
  · rintro ⟨W,hW,rfl⟩
    exact ⟨fun x => W {x}, (finite_measure_represents_iff H y W).mp hW, rfl⟩
  · rintro ⟨U,⟨hU,hy⟩,rfl⟩
    let W := ∑ x : X, VectorMeasure.dirac x (U x)
    have hY : (fun j => ∑ x : X, pair (H j x) (U x)) = y := funext hy
    refine ⟨W,hY ▸ representsMeasured_sum_ats H U hU Finset.univ,?_⟩
    dsimp [W]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single_of_mem x₀ (Finset.mem_univ x₀)]
    · exact VectorMeasure.dirac_apply_of_mem (measurableSet_singleton _) rfl
    · intro x _ hx
      exact VectorMeasure.dirac_apply_of_notMem hx

omit [Fintype X] [MeasurableSingletonClass X] [MeasurableSpace X] [DecidableEq n] in
/-- For Hermitian tests the complex trace equations and the real test equations coincide. -/
theorem represents_iff_complex_trace {k : Type*} [Fintype X]
    (H : k → X → Mat n) (hH : ∀ j i, (H j i).IsHermitian) (y : k → ℝ) (U : X → Mat n) :
    Represents H y U ↔
      (∀ i, 0 ≤ U i) ∧ ∀ j, (∑ i, (H j i * U i).trace) = Complex.ofReal (y j) := by
  refine and_congr_right fun hU => forall_congr' fun j => ?_
  constructor
  · intro h
    apply Complex.ext
    · simpa only [pair, Complex.re_sum, Complex.ofReal_re] using h
    · simp [Complex.im_sum, pair_im_eq_zero (hH j _) (hU _).posSemidef.isHermitian]
  · intro h
    simpa [pair, Complex.re_sum] using congrArg Complex.re h

end OrderConvexMasses
