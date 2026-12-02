import SparseMomentExtension.GramSection
import Mathlib.Topology.Algebra.Module.TopDualPairing
import SparseMomentExtension.SphereDual
import ToricDualSextics.Gram
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # The exact atomic cone of level-four lifted moment matrices -/

open Set MvPolynomial
open scoped BigOperators Matrix.Norms.Elementwise

namespace ToricDualSextics

open SparseMomentExtension

abbrev Mat := Fin 10 → Fin 10 → ℝ

/-- Use the coordinate norm on the ambient pair array. -/
def asMat (A : GramMatrix) : Mat := fun i j => A i j

def asGram (A : Mat) : GramMatrix := Matrix.of A

@[simp] theorem asMat_apply (A : GramMatrix) (i j : Fin 10) : asMat A i j = A i j := rfl

@[simp] theorem asGram_apply (A : Mat) (i j : Fin 10) : asGram A i j = A i j := rfl

@[simp] theorem asGram_asMat (A : GramMatrix) : asGram (asMat A) = A := rfl


/-- The actual real unit representatives satisfying the six equations. -/
def unitLocus : Set (Coords ℝ) :=
  {p | Equations p} ∩ formSphere (Fin 10)

/-- The matrix of quadratic evaluations at a real representative. -/
def liftedAtom (p : Coords ℝ) : Mat := fun i j => p i * p j

private noncomputable def entryEval (i j : Fin 10) : Mat →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : (Fin 10 → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : Mat →L[ℝ] (Fin 10 → ℝ))

@[simp] private theorem entryEval_apply (i j : Fin 10) (A : Mat) :
    entryEval i j A = A i j := rfl

/-- The continuous dual evaluated by the entrywise Euclidean pairing. -/
noncomputable def matrixFunctional (M : Mat) : Mat →L[ℝ] ℝ :=
  ∑ i, ∑ j, M i j • entryEval i j

theorem matrixFunctional_apply (M A : Mat) :
    matrixFunctional M A = ∑ i, ∑ j, M i j * A i j := by
  simp [matrixFunctional]

noncomputable def matrixFunctionalLinear : Mat →ₗ[ℝ] (Mat →L[ℝ] ℝ) where
  toFun := matrixFunctional
  map_add' M N := by
    ext A
    simp [matrixFunctional_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r M := by
    ext A
    simp [matrixFunctional_apply, mul_assoc, Finset.mul_sum]

theorem matrixFunctional_liftedAtom (p : Coords ℝ) (A : Mat) :
    matrixFunctional (liftedAtom p) A = quadratic (asGram A) p := by
  rw [matrixFunctional_apply, quadratic]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

theorem matrixFunctional_injective : Function.Injective matrixFunctional := by
  intro M N h
  ext i j
  let E : Mat := Function.update 0 i (Function.update 0 j 1)
  have he := congrArg (fun l : Mat →L[ℝ] ℝ => l E) h
  simp only [matrixFunctional_apply] at he
  have eval (T : Mat) : (∑ k, ∑ l, T k l * E k l) = T i j := by
    rw [Finset.sum_eq_single i]
    · simp only [E, Function.update_self]
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hl
        simp [Function.update_of_ne hl]
      · simp
    · intro k _ hk
      simp [E, Function.update_of_ne hk]
    · simp
  exact (eval M).symm.trans (he.trans (eval N))

theorem continuous_liftedDualAtom :
    Continuous (fun p : Coords ℝ => matrixFunctional (liftedAtom p)) := by
  change Continuous (fun p : Coords ℝ => ∑ i, ∑ j, (p i * p j) • entryEval i j)
  fun_prop

theorem isCompact_unitLocus : IsCompact unitLocus :=
  isCompact_formSphere.of_isClosed_subset
    (equations_closed.inter (isCompact_formSphere (κ := Fin 10)).isClosed) inter_subset_right

noncomputable def tailUnit : Coords ℝ := prefixVector 0 0 0 1 0 0

theorem tailUnit_mem : tailUnit ∈ unitLocus := by
  refine ⟨prefix_equations _ _ _ _ _ _, ?_⟩
  change (∑ j : Fin 10, tailUnit j ^ 2) = 1
  norm_num [tailUnit, prefixVector, Fin.sum_univ_succ]

theorem matrixFunctional_apply_unit (p : Coords ℝ) (hp : p ∈ unitLocus) :
    matrixFunctional (liftedAtom p) (asMat 1) = 1 := by
  rw [matrixFunctional_apply]
  change (∑ i, ∑ j, p i * p j * (1 : GramMatrix) i j) = 1
  simp_rw [Matrix.one_apply]
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, ← pow_two] using (show (∑ i, p i ^ 2) = 1 from hp.2)

private theorem equations_smul (c : ℝ) {p : Coords ℝ} (hp : Equations p) :
    Equations (c • p) := by
  rcases hp with ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
  · linear_combination c ^ 2 * h₁
  · linear_combination c ^ 2 * h₂
  · linear_combination c ^ 2 * h₃
  · linear_combination c ^ 3 * h₄
  · linear_combination c ^ 3 * h₅
  · linear_combination c ^ 2 * h₆

private theorem quadratic_smul (A : Mat) (r : ℝ) (p : Coords ℝ) :
    quadratic (asGram A) (r • p) = r ^ 2 * quadratic (asGram A) p :=
  SparseMomentExtension.quadratic_scale (asGram A) r p

/-- Every nonzero lifted solution is a positive multiple of a unit solution. -/
theorem exists_positive_unit_scale {p : Coords ℝ} (hp : Equations p) (hp0 : p ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ u ∈ unitLocus, r • u = p := by
  have hex : ∃ i, p i ≠ 0 := by
    by_contra! h
    exact hp0 (funext h)
  obtain ⟨i, hi⟩ := hex
  let T := ∑ j, p j ^ 2
  have hT : 0 < T := (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (p j)) (Finset.mem_univ i))
  let r := Real.sqrt T
  have hr : 0 < r := Real.sqrt_pos.mpr hT
  have hr2 : r ^ 2 = T := Real.sq_sqrt hT.le
  let u : Coords ℝ := r⁻¹ • p
  have hu : u ∈ unitLocus := by
    refine ⟨equations_smul _ hp, ?_⟩
    change (∑ j, (r⁻¹ * p j) ^ 2) = 1
    simp_rw [mul_pow]
    rw [← Finset.mul_sum, show (∑ j, p j ^ 2) = T from rfl, ← hr2, ← mul_pow,
      inv_mul_cancel₀ hr.ne', one_pow]
  have he : r • u = p := by simp [u, smul_smul, mul_inv_cancel₀ hr.ne']
  exact ⟨r, hr, u, hu, he⟩

private theorem quadratic_nonnegative_of_unit (A : Mat)
    (h : ∀ p ∈ unitLocus, 0 ≤ quadratic (asGram A) p) :
    ∀ p, Equations p → 0 ≤ quadratic (asGram A) p := by
  intro p hp
  by_cases hp0 : p = 0
  · subst p
    simp [quadratic]
  obtain ⟨r, _, u, hu, he⟩ := exists_positive_unit_scale hp hp0
  rw [← he, quadratic_smul]
  exact mul_nonneg (sq_nonneg _) (h u hu)

noncomputable def atomFunctionals : Set (Mat →L[ℝ] ℝ) :=
  (fun p => matrixFunctional (liftedAtom p)) '' unitLocus

noncomputable def liftedDualCone : ProperCone ℝ (Mat →L[ℝ] ℝ) :=
  ⟨PointedCone.hull ℝ atomFunctionals, by
    let unit := (topDualPairing ℝ Mat).flip.toContPerfPair (asMat 1)
    apply isClosed_hull_of_compact_normalized atomFunctionals
      (isCompact_unitLocus.image continuous_liftedDualAtom)
      (Set.Nonempty.image _ (⟨tailUnit, tailUnit_mem⟩ : unitLocus.Nonempty)) unit
    rintro _ ⟨u, hu, rfl⟩
    exact matrixFunctional_apply_unit u hu⟩

private theorem symm_eval_sum {f : Mat} {A : Mat} (hf : ∀ i j, f i j = f j i) :
    matrixFunctional f (fun i j ↦ A j i) = matrixFunctional f A := by
  rw [matrixFunctional_apply, matrixFunctional_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hf j i]

private theorem symmetrization_eval {f A : Mat} (hf : ∀ i j, f i j = f j i) :
    matrixFunctional f ((2 : ℝ)⁻¹ • (A + (fun i j ↦ A j i))) = matrixFunctional f A := by
  rw [map_smul, map_add, symm_eval_sum hf (A := A), smul_eq_mul]
  ring

/-- Positivity on the whole Gram image is precisely membership in the closed
conic hull of the actual projective unit evaluations. -/
theorem dualC4_iff_liftedDualCone (L : Form →ₗ[ℝ] ℝ) :
    InDualC4 L ↔ matrixFunctional (asMat (momentMatrix L)) ∈ liftedDualCone := by
  let pair := topDualPairing ℝ Mat
  have tests (A : Mat) :
      A ∈ ProperCone.dual pair (liftedDualCone : Set (Mat →L[ℝ] ℝ)) ↔
        ∀ p, Equations p → 0 ≤ quadratic (asGram A) p := by
    constructor
    · intro h
      apply quadratic_nonnegative_of_unit A
      intro p hp
      rw [← matrixFunctional_liftedAtom]
      exact h (PointedCone.subset_hull ⟨p, hp, rfl⟩)
    · intro h
      let pos := (ProperCone.dual pair.flip ({A} : Set Mat)).toPointedCone
      have hpos : liftedDualCone.toPointedCone ≤ pos := Submodule.span_le.mpr (by
        rintro _ ⟨p, hp, rfl⟩ x he
        rw [Set.mem_singleton_iff] at he
        subst x
        change 0 ≤ matrixFunctional (liftedAtom p) A
        rw [matrixFunctional_liftedAtom]
        exact h p hp.1)
      intro l hl
      exact hpos hl (mem_singleton A)
  have moment_eval (A : Mat) :
      matrixFunctional (asMat (momentMatrix L)) A = L (gram (asGram A)) := by
    rw [matrixFunctional_apply, gram_pairing]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have symM (i j : Fin 10) : asMat (momentMatrix L) i j = asMat (momentMatrix L) j i := by
    simp [momentMatrix, mul_comm]
  constructor
  · intro h
    rw [← liftedDualCone.dual_flip_dual pair]
    intro A hA
    let S : Mat := (2 : ℝ)⁻¹ • (A + (fun i j ↦ A j i))
    have symS (i j : Fin 10) : S i j = S j i := by
      simp [S, add_comm]
    have posS (p : Coords ℝ) (hp : Equations p) : 0 ≤ quadratic (asGram S) p := by
      rw [← matrixFunctional_liftedAtom,
        symmetrization_eval (f := liftedAtom p) (A := A)
          (fun i j => mul_comm (p i) (p j)), matrixFunctional_liftedAtom]
      exact (tests A).mp hA p hp
    change 0 ≤ matrixFunctional (asMat (momentMatrix L)) A
    rw [← symmetrization_eval symM (A := A), moment_eval]
    exact h _ ⟨asGram S, symS, posS, rfl⟩
  · rintro h _ ⟨A, _, hA, rfl⟩
    change 0 ≤ L (gram (asGram (asMat A)))
    rw [← moment_eval]
    have h' : asMat A ∈ ProperCone.dual pair (liftedDualCone : Set (Mat →L[ℝ] ℝ)) :=
      (tests (asMat A)).mpr hA
    exact h' h

end ToricDualSextics
