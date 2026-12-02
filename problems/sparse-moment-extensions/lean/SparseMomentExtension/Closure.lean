import SparseMomentExtension.Duality
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Matrix.Order

/-!
# Closed restriction images and the sextic boundary obstruction
-/

open Set Filter
open scoped Topology BigOperators

namespace SparseMomentExtension

section PolarTransport

variable {E F X Y : Type*}
  [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
  [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
  [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
  [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
  [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]

theorem restriction_closure_dual
    (p : E →ₗ[ℝ] X →ₗ[ℝ] ℝ) (q : F →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    [p.IsContPerfPair] [q.IsContPerfPair] (C : ProperCone ℝ E)
    (inclusion : F →L[ℝ] E) (restriction : X →L[ℝ] Y)
    (adjoint : ∀ x y, q y (restriction x) = p (inclusion y) x) :
    ((ProperCone.dual p (C : Set E)).map restriction) =
      ProperCone.dual q ((C.comap inclusion : ProperCone ℝ F) : Set F) := by
  have hp : ProperCone.dual q.flip
      (((ProperCone.dual p (C : Set E)).map restriction : ProperCone ℝ Y) : Set Y) =
        C.comap inclusion := by
    ext y
    rw [ProperCone.mem_comap]
    conv_rhs => rw [← C.dual_flip_dual p]
    simp only [ProperCone.mem_dual, LinearMap.flip_apply]
    constructor
    · intro h x hx
      rw [← adjoint]
      exact h (subset_closure ⟨x, hx, rfl⟩)
    · intro h z hz
      have hC : IsClosed {z : Y | 0 ≤ q y z} :=
        isClosed_le continuous_const (q.toContPerfPair y).continuous
      apply (closure_minimal ?_ hC) hz
      rintro _ ⟨x, hx, rfl⟩
      simpa [adjoint] using h hx
  rw [← hp]
  exact (ProperCone.dual_dual_flip q _).symm

theorem equal_restriction_closures
    (p : E →ₗ[ℝ] X →ₗ[ℝ] ℝ) (q : F →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    [p.IsContPerfPair] [q.IsContPerfPair] (C P : ProperCone ℝ E)
    (inclusion : F →L[ℝ] E) (restriction : X →L[ℝ] Y)
    (adjoint : ∀ x y, q y (restriction x) = p (inclusion y) x)
    (sameSection : C.comap inclusion = P.comap inclusion) :
    ((ProperCone.dual p (C : Set E)).map restriction) =
      ((ProperCone.dual p (P : Set E)).map restriction) := by
  rw [restriction_closure_dual p q C inclusion restriction adjoint,
    restriction_closure_dual p q P inclusion restriction adjoint, sameSection]

end PolarTransport

/-- The seven retained cubics are ordered as in the ternary-sextic level four. -/
def sexticPrefix (t : ℝ) : Fin 7 → ℝ := ![t ^ 2, 0, t, 0, 0, 1, 0]

noncomputable def sexticAtom (t : ℝ) : Fin 7 → Fin 7 → ℝ :=
  fun i j ↦ sexticPrefix t i * sexticPrefix t j

theorem sexticPrefix_scaling (t : ℝ) (i : Fin 7) :
    t * sexticPrefix t i = atPoint (cubicExponent (Fin.castLE (by decide) i)) ![t, 0, 1] := by
  fin_cases i <;> simp [sexticPrefix, atPoint, monomial, cubicExponent_coordinates] <;> ring

/-- The scaled seven coordinates are a projection of the existing full sextic chart. -/
theorem sexticPrefix_boundaryCurve (u : ℝ) (i : Fin 7) :
    sexticPrefix (u ^ 3) i =
      ToricDualSextics.boundaryCurve 1 0 0 0 0 u (Fin.castLE (by decide) i) := by
  fin_cases i <;>
    norm_num [sexticPrefix, ToricDualSextics.boundaryCurve, ← pow_mul, Fin.castLE,
      Fin.isValue, Matrix.cons_val_succ]

theorem sextic_boundary_limit :
    sexticAtom 0 ∈ closure {M | ∃ t : ℝ, 0 < t ∧ M = sexticAtom t} := by
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨fun n : ℕ ↦ sexticAtom ((1 / ((n : ℝ) + 1)) ^ 3), ?_, ?_⟩
  · intro n
    exact ⟨_, by positivity, rfl⟩
  · have hp (i : Fin 7) : Continuous (fun u : ℝ ↦ sexticPrefix (u ^ 3) i) := by
      simp_rw [sexticPrefix_boundaryCurve]
      exact continuous_pi_iff.mp (ToricDualSextics.continuous_boundaryCurve 1 0 0 0 0) _
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simpa [sexticAtom, Function.comp_def, Pi.mul_apply] using
      (((hp i).mul (hp j)).tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat

theorem psd_zero_row {n : Type*} [Finite n] {M : Matrix n n ℝ}
    (h : M.PosSemidef) (i j : n) (hi : M i i = 0) : M i j = 0 := by
  classical
  let := Fintype.ofFinite n
  open scoped MatrixOrder in
  have hb := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  obtain ⟨B, hB⟩ := hb
  have hx : ∑ k, B k i ^ 2 = 0 := by
    rw [hB] at hi
    simpa [Matrix.mul_apply, Matrix.star_apply, sq] using hi
  have hz (k : n) : B k i = 0 := by
    have hf := (Finset.sum_eq_zero_iff_of_nonneg fun k (_ : k ∈ Finset.univ) ↦
      sq_nonneg (B k i)).mp hx k (Finset.mem_univ k)
    exact eq_zero_of_pow_eq_zero hf
  rw [hB, Matrix.mul_apply]
  simp [Matrix.star_apply, hz]

theorem sextic_boundary_no_psd_completion (M : Matrix (Fin 10) (Fin 10) ℝ)
    (h : M.PosSemidef) (h00 : M 0 0 = sexticAtom 0 0 0)
    (h55 : M 5 5 = sexticAtom 0 5 5)
    (first : M 0 5 = M 2 2) (second : M 2 9 = M 5 5) : False := by
  have h₀ : M 0 0 = 0 := by simpa [sexticAtom, sexticPrefix] using h00
  have h₂ : M 2 2 = 0 := first.symm.trans (psd_zero_row h 0 5 h₀)
  have h₅ : M 5 5 = 0 := second.symm.trans (psd_zero_row h 2 9 h₂)
  rw [h₅] at h55
  change (0 : ℝ) = 1 * 1 at h55
  norm_num at h55

theorem sextic_boundary_no_moment_completion
    (moments : Exponents → ℝ) (M : Matrix (Fin 10) (Fin 10) ℝ)
    (h : M.PosSemidef)
    (entries : ∀ i j, M i j = moments (addExponents (cubicExponent i) (cubicExponent j)))
    (hprefix : ∀ i j : Fin 7, M (Fin.castLE (by decide) i) (Fin.castLE (by decide) j) =
      sexticAtom 0 i j) : False := by
  refine sextic_boundary_no_psd_completion M h (hprefix 0 0) (hprefix 5 5) ?_ ?_
  · rw [entries, entries]
    congr 1
    simp only [cubicExponent_coordinates]
    decide
  · rw [entries, entries]
    congr 1
    simp only [cubicExponent_coordinates]
    decide

end SparseMomentExtension
