import ExactAtomicMasses.ExactCubature
import ExactAtomicMasses.Trace
import ExactAtomicMasses.Closure

/-! # The exact two-by-two interval example on arbitrary Borel measures -/

open Matrix Set MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ExactAtomicMasses

open OrderConvexMasses
open MatrixMeasureSupport
attribute [local instance] ResolventParameters.matrixRealNormedSpace

abbrev RealInterval := Set.Icc (0 : ℝ) 1
def leftEndpoint : RealInterval := ⟨0, by simp⟩
def rightEndpoint : RealInterval := ⟨1, by simp⟩

noncomputable def intervalTests (j : Fin 3) (x : RealInterval) : Mass :=
  ![(1 : Mass), diag (-x.val) 1, diag 0 x.val] j

def intervalData : Fin 3 → ℝ := ![1, 0, 0]

private theorem intervalTest_identity (x : RealInterval) (A : Mass) :
    pair (intervalTests 0 x) A = a A + d A :=
  identity_test A

private theorem intervalTest_balance (x : RealInterval) (A : Mass) :
    pair (intervalTests 1 x) A = d A - x.val * a A :=
  balance_test x.val A

private theorem intervalTest_support (x : RealInterval) (A : Mass) :
    pair (intervalTests 2 x) A = x.val * d A :=
  support_test x.val A

private theorem exactMass_of_measuredInterval {A : Mass}
    (h : A ∈ MeasuredMass intervalTests intervalData leftEndpoint) :
    ExactMass A := by
  classical
  obtain ⟨W, hW, rfl⟩ := h
  have hA : (W {leftEndpoint}).PosSemidef := by
    obtain ⟨hp, _⟩ := hW
    exact hp _ (measurableSet_singleton _)
  obtain ⟨k, z, M, hM, hd, hsum⟩ := exists_exact_marked_cubature
    intervalTests 0 leftEndpoint (ε := 1) zero_lt_one
    (fun x => by change (1 : ℝ) • (1 : Mass) ≤ 1; simp)
    (show 0 < intervalData 0 by norm_num [intervalData]) hW
  let x (i : Fin k) : RealInterval := if z i = leftEndpoint then rightEndpoint else z i
  let B (i : Fin k) : Mass := if z i = leftEndpoint then 0 else M i
  let C (i : Fin k) : Mass := if z i = leftEndpoint then M i else 0
  have hC : (∑ i, C i) = W {leftEndpoint} := by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : z i = leftEndpoint <;> simp [C, hi]
  have hsplit (j : Fin 3) :
      pair (intervalTests j leftEndpoint) (W {leftEndpoint}) +
        ∑ i, pair (intervalTests j (x i)) (B i) = intervalData j := by
    rw [← hC, sum_pair, ← Finset.sum_add_distrib, ← hd j]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : z i = leftEndpoint
    · simp [x, B, C, hi]
    · simp [x, B, C, hi]
  refine ⟨hA, k, fun i => (x i).val, B, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : z i = leftEndpoint
    · simp [x, B, hi, rightEndpoint, Matrix.PosSemidef.zero]
    · have hne : (z i).val ≠ 0 := fun he => hi (Subtype.ext he)
      exact ⟨by simpa only [x, if_neg hi] using (z i).property.1.lt_of_ne (Ne.symm hne),
        (x i).property.2, by simpa only [B, if_neg hi] using hM i⟩
  · simpa only [intervalTest_identity, show intervalData 0 = 1 from rfl] using hsplit 0
  · simpa only [intervalTest_balance, show leftEndpoint.val = 0 from rfl, zero_mul,
      sub_zero, show intervalData 1 = 0 from rfl] using hsplit 1
  · simpa only [intervalTest_support, show leftEndpoint.val = 0 from rfl, zero_mul,
      zero_add, show intervalData 2 = 0 from rfl] using hsplit 2

/-- A realizing measure needs only the marked point and one other site. -/
theorem measuredInterval_two_atoms {A : Mass} (h : ExactMass A) :
    ∃ (x : RealInterval) (B : Mass), x ≠ leftEndpoint ∧ B.PosSemidef ∧
      RepresentsMeasured intervalTests intervalData
        (VectorMeasure.dirac leftEndpoint A + VectorMeasure.dirac x B) ∧
      (VectorMeasure.dirac leftEndpoint A + VectorMeasure.dirac x B) {leftEndpoint} = A := by
  classical
  obtain ⟨hA, hzero | ⟨hd, hbound⟩⟩ := (exactMass_iff A).mp h
  · have hm : (fun j => pair (intervalTests j leftEndpoint) A) = intervalData := by
      funext j
      subst A
      fin_cases j <;> simp [intervalTest_identity, intervalTest_balance, intervalTest_support,
        leftEndpoint, intervalData]
    refine ⟨rightEndpoint, 0, ?_, Matrix.PosSemidef.zero, ?_, ?_⟩
    · intro he
      have := congrArg Subtype.val he
      norm_num [rightEndpoint, leftEndpoint] at this
    · simpa using (hm ▸ representsMeasured_atom intervalTests leftEndpoint hA.nonneg)
    · change VectorMeasure.dirac leftEndpoint A {leftEndpoint} +
        VectorMeasure.dirac rightEndpoint (0 : Mass) {leftEndpoint} = A
      simp [VectorMeasure.dirac_apply_of_mem (measurableSet_singleton _) (mem_singleton _)]
  · let l : ℝ := 1 - a A - d A
    have hdl : d A ≤ l := by dsimp [l]; linarith
    have hl : 0 < l := hd.trans_le hdl
    let p : RealInterval := ⟨d A / l, (div_pos hd hl).le, (div_le_one hl).mpr hdl⟩
    let B := diag l 0
    have hp : p ≠ leftEndpoint := fun h => (div_pos hd hl).ne'
      (congrArg Subtype.val h)
    have hb := (diag_posSemidef hl.le le_rfl).nonneg
    have hm : (fun j => pair (intervalTests j leftEndpoint) A + pair (intervalTests j p) B) =
        intervalData := by
      funext j
      fin_cases j
      · simp [intervalTest_identity, B, l, intervalData]
      · simp [intervalTest_balance, B, p, leftEndpoint, intervalData, div_mul_cancel₀ _ hl.ne']
      · simp [intervalTest_support, B, leftEndpoint, intervalData]
    have hr := representsMeasured_add (representsMeasured_atom intervalTests leftEndpoint hA.nonneg)
      (representsMeasured_atom intervalTests p hb)
    refine ⟨p, B, hp, hb.posSemidef, hm ▸ hr, ?_⟩
    change VectorMeasure.dirac leftEndpoint A {leftEndpoint} +
      VectorMeasure.dirac p B {leftEndpoint} = A
    rw [VectorMeasure.dirac_apply_of_mem (measurableSet_singleton _) (mem_singleton _),
      VectorMeasure.dirac_apply_of_notMem (fun h => hp (mem_singleton_iff.mp h)), add_zero]

private theorem measuredInterval_of_exactMass {A : Mass} (h : ExactMass A) :
    A ∈ MeasuredMass intervalTests intervalData leftEndpoint := by
  obtain ⟨p, B, _, _, hW, he⟩ := measuredInterval_two_atoms h
  exact ⟨VectorMeasure.dirac leftEndpoint A + VectorMeasure.dirac p B, hW, he⟩

/-- The actual Borel interval mass set and the exact interval model coincide. -/
theorem measuredInterval_eq_exactMass :
    MeasuredMass intervalTests intervalData leftEndpoint = {A | ExactMass A} :=
  Set.ext fun _ => ⟨exactMass_of_measuredInterval, measuredInterval_of_exactMass⟩

theorem measuredInterval_iff (A : Mass) :
    A ∈ MeasuredMass intervalTests intervalData leftEndpoint ↔
      A.PosSemidef ∧ (A = diag 1 0 ∨ 0 < d A ∧ a A + 2 * d A ≤ 1) := by
  rw [measuredInterval_eq_exactMass]
  exact exactMass_iff A

theorem measuredInterval_closure :
    closure (MeasuredMass intervalTests intervalData leftEndpoint) =
      {A : Mass | A.PosSemidef ∧ a A + 2 * d A ≤ 1} := by
  rw [measuredInterval_eq_exactMass]
  exact closure_exactMass

theorem measuredInterval_missing :
    closure (MeasuredMass intervalTests intervalData leftEndpoint) \
        MeasuredMass intervalTests intervalData leftEndpoint =
      (fun u : ℝ => diag u 0) '' Ico 0 1 := by
  rw [measuredInterval_eq_exactMass]
  exact missing_masses

theorem measuredInterval_downward :
    {A : Mass | A.PosSemidef ∧ ∃ B, B ∈ MeasuredMass intervalTests intervalData leftEndpoint ∧
      (B - A).PosSemidef} = closure (MeasuredMass intervalTests intervalData leftEndpoint) := by
  rw [measuredInterval_eq_exactMass]
  exact downward_exactMass_eq_closure

end ExactAtomicMasses
