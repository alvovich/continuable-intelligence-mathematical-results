import SparseMomentExtension.LexRestriction
import SparseMomentExtension.CompactConic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Full homogeneous moment duals from sphere evaluations
-/

open MvPolynomial Set
open scoped BigOperators

namespace SparseMomentExtension

variable {κ : Type*} [Fintype κ]

/-- The unit sphere for the Euclidean quadratic norm, in ordinary coordinates. -/
def formSphere (κ : Type*) [Fintype κ] : Set (κ → ℝ) :=
  {x | (∑ j, x j ^ 2) = 1}

theorem isCompact_formSphere : IsCompact (formSphere κ) := by
  let box : Set (κ → ℝ) := {x | ∀ j, x j ∈ Icc (-1 : ℝ) 1}
  have hbox : IsCompact box := isCompact_pi_infinite (fun _ ↦ isCompact_Icc)
  have hs : IsClosed (formSphere κ) := isClosed_eq (by fun_prop) continuous_const
  refine hbox.of_isClosed_subset hs ?_
  intro x hx j
  have hle : x j ^ 2 ≤ ∑ i, x i ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ j)
  rw [show (∑ i, x i ^ 2) = 1 from hx] at hle
  exact abs_le.mp (by simpa using hle)

theorem nonempty_formSphere [Nonempty κ] : (formSphere κ).Nonempty := by
  classical
  let t : κ := Classical.choice ‹Nonempty κ›
  refine ⟨Pi.single t 1, ?_⟩
  change (∑ j, ((Pi.single t 1 : κ → ℝ) j) ^ 2) = 1
  rw [Finset.sum_eq_single t]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- A monomial evaluation in the full or retained coefficient column. -/
def exponentEval (α : κ →₀ ℕ) (x : κ → ℝ) : ℝ :=
  ∏ j, x j ^ α j

theorem exponentEval_scale (α : κ →₀ ℕ) (c : ℝ) (x : κ → ℝ) :
    exponentEval α (c • x) = c ^ α.degree * exponentEval α x := by
  simp_rw [exponentEval, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]

theorem continuous_exponentEval (α : κ →₀ ℕ) : Continuous (exponentEval α) := by
  unfold exponentEval
  fun_prop

section Forms

variable (a : κ → ℕ) [Fintype (FormExponent κ (doubledDegree a))]

theorem formEvaluation_apply_formula (x : κ → ℝ) (y : FormCoords κ (doubledDegree a)) :
    formEvaluation a x y = ∑ i, y i * exponentEval i.val x := by
  change eval x (∑ i, MvPolynomial.monomial i.val (y i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rfl

theorem formEvaluation_formula (x : κ → ℝ) :
    formEvaluation a x = ∑ i : FormExponent κ (doubledDegree a),
      exponentEval i.val x • (ContinuousLinearMap.proj i : _ →L[ℝ] ℝ) := by
  ext y
  rw [formEvaluation_apply_formula]
  simp [mul_comm]

theorem continuous_formEvaluation : Continuous (formEvaluation a) := by
  rw [show formEvaluation a = fun x ↦ ∑ i : FormExponent κ (doubledDegree a),
    exponentEval i.val x • (ContinuousLinearMap.proj i : _ →L[ℝ] ℝ) from
    funext (formEvaluation_formula a)]
  exact continuous_finsetSum _ (fun i _ ↦ (continuous_exponentEval i.val).smul continuous_const)

theorem formEvaluation_scale (c : ℝ) (x : κ → ℝ) :
    formEvaluation a (c • x) = c ^ doubledDegree a • formEvaluation a x := by
  ext f
  rw [formEvaluation_apply_formula]
  simp only [smul_apply, smul_eq_mul, formEvaluation_apply_formula,
    exponentEval_scale, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ by rw [i.property]; ring)

private noncomputable def normalizingForm : MvPolynomial κ ℝ :=
  (∑ j : κ, (X j : MvPolynomial κ ℝ) ^ 2) ^ (∑ j, a j)

omit [Fintype (FormExponent κ (doubledDegree a))] in
private theorem normalizingForm_homogeneous :
    (normalizingForm a).IsHomogeneous (doubledDegree a) := by
  have hg : (∑ j : κ, (X j : MvPolynomial κ ℝ) ^ 2) ∈ homogeneousSubmodule κ ℝ 2 :=
    Submodule.sum_mem _ (fun i _ ↦ by
      change ((X i : MvPolynomial κ ℝ) ^ 2).IsHomogeneous 2
      simpa only [one_mul] using (isHomogeneous_X (R := ℝ) i).pow 2)
  have hh := (show (∑ j : κ, (X j : MvPolynomial κ ℝ) ^ 2).IsHomogeneous 2 from hg).pow (∑ j, a j)
  simpa [normalizingForm, doubledDegree, two_mul] using hh

/-- The actual full evaluation functionals obtained from the compact unit sphere. -/
def sphereEvaluationSet : Set (FormCoords κ (doubledDegree a) →L[ℝ] ℝ) :=
  formEvaluation a '' formSphere κ

theorem isClosed_sphereEvaluation_cone [Nonempty κ] :
    IsClosed (PointedCone.hull ℝ (sphereEvaluationSet a) :
      Set (FormCoords κ (doubledDegree a) →L[ℝ] ℝ)) := by
  have hcomp : IsCompact (sphereEvaluationSet a) :=
    (isCompact_formSphere (κ := κ)).image (continuous_formEvaluation a)
  have hne : (sphereEvaluationSet a).Nonempty := nonempty_formSphere.image _
  have hm : normalizingForm a ∈ (fullPolynomial a).range := by
    rw [fullPolynomial, formCoords_range]
    exact normalizingForm_homogeneous a
  obtain ⟨y, hy⟩ := hm
  let unit : (FormCoords κ (doubledDegree a) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (topDualPairing ℝ _).flip.toContPerfPair y
  apply isClosed_hull_of_compact_normalized _ hcomp hne unit
  rintro _ ⟨x, hx, rfl⟩
  change eval x (fullPolynomial a y) = 1
  rw [hy]
  simp [normalizingForm, show (∑ j, x j ^ 2) = 1 from hx]

/-- All evaluations are nonnegative multiples of sphere evaluations (including zero). -/
theorem formEvaluation_mem_sphere_cone (x : κ → ℝ) (hdegree : 0 < ∑ j, a j) :
    formEvaluation a x ∈ PointedCone.hull ℝ (sphereEvaluationSet a) := by
  let K := PointedCone.hull ℝ (sphereEvaluationSet a)
  by_cases hx : x = 0
  · subst x
    have hD : doubledDegree a ≠ 0 := by unfold doubledDegree; omega
    have hzero : formEvaluation a (0 : κ → ℝ) = 0 := by
      simpa only [zero_smul, zero_pow hD] using formEvaluation_scale a 0 (0 : κ → ℝ)
    rw [hzero]
    exact K.zero_mem
  · have hex : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    obtain ⟨i, hi⟩ := hex
    let T := ∑ j, x j ^ 2
    have hT : 0 < T := (sq_pos_of_ne_zero hi).trans_le
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))
    let r := Real.sqrt T
    have hr : 0 < r := Real.sqrt_pos.mpr hT
    have hr2 : r ^ 2 = T := Real.sq_sqrt hT.le
    let u : κ → ℝ := r⁻¹ • x
    have hu : u ∈ formSphere κ := by
      change (∑ j, (r⁻¹ * x j) ^ 2) = 1
      simp_rw [mul_pow]
      rw [← Finset.mul_sum, show (∑ j, x j ^ 2) = T from rfl, ← hr2, ← mul_pow,
        inv_mul_cancel₀ hr.ne', one_pow]
    have he : r • u = x := by simp [u, smul_smul, mul_inv_cancel₀ hr.ne']
    have hmem : formEvaluation a u ∈ K := PointedCone.subset_hull ⟨u, hu, rfl⟩
    rw [← he, formEvaluation_scale]
    exact K.smul_mem (pow_nonneg hr.le _) hmem

/-- The full dual of the nonnegative homogeneous cone is exactly the finite
positive hull of sphere evaluations. -/
theorem full_positive_dual_eq_sphere_cone [Nonempty κ] (hdegree : 0 < ∑ j, a j) :
    (ProperCone.dual (topDualPairing ℝ (FormCoords κ (doubledDegree a))).flip
      (fullNonnegative a : Set (FormCoords κ (doubledDegree a))) :
        Set (FormCoords κ (doubledDegree a) →L[ℝ] ℝ)) =
      PointedCone.hull ℝ (sphereEvaluationSet a) := by
  let E := FormCoords κ (doubledDegree a)
  let p := topDualPairing ℝ E
  let K : ProperCone ℝ (E →L[ℝ] ℝ) :=
    ⟨PointedCone.hull ℝ (sphereEvaluationSet a), isClosed_sphereEvaluation_cone a⟩
  have hP : fullNonnegative a = ProperCone.dual p (K : Set (E →L[ℝ] ℝ)) := by
    apply le_antisymm
    · intro f hf
      have hr : ∀ x ∈ Set.range (formEvaluation a), 0 ≤ x f := hf
      let pos := (ProperCone.dual p.flip ({f} : Set E)).toPointedCone
      have hpos : K.toPointedCone ≤ pos := Submodule.span_le.mpr (by
        rintro _ ⟨x, _, rfl⟩
        intro _ he
        rw [Set.mem_singleton_iff] at he
        exact he ▸ hr _ ⟨x, rfl⟩)
      intro L hL
      exact hpos hL (Set.mem_singleton f)
    · intro f hf
      rintro _ ⟨x, rfl⟩
      exact hf (formEvaluation_mem_sphere_cone a x hdegree)
  change (ProperCone.dual p.flip (fullNonnegative a : Set E) : Set (E →L[ℝ] ℝ)) =
    (K : Set (E →L[ℝ] ℝ))
  rw [hP, K.dual_flip_dual p]

end Forms

end SparseMomentExtension
