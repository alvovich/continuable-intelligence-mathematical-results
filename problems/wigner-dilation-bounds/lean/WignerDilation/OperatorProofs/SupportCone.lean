import Mathlib.Analysis.Convex.Cone.Closure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Defs

/-! # Exact normalized order inequalities and support certificates -/

open ContinuousLinearMap Set

namespace WignerDilation.OperatorProofs

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The level set checked by the inequalities of a pencil support cone. -/
def dualFeasible (C : ConvexCone ℝ ((E →L[ℝ] ℝ) × ℝ)) : Set E :=
  {x | ∀ v ∈ C, v.1 x ≤ v.2}

theorem dualFeasible_isClosed (C : ConvexCone ℝ ((E →L[ℝ] ℝ) × ℝ)) :
    IsClosed (dualFeasible C) := by
  rw [show dualFeasible C = {x : E | ∀ v : C, v.val.1 x ≤ v.val.2} by
    ext x
    exact ⟨fun h v => h v.val v.property, fun h v hv => h ⟨v, hv⟩⟩]
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun v => isClosed_le v.val.1.continuous continuous_const

theorem dualFeasible_convex (C : ConvexCone ℝ ((E →L[ℝ] ℝ) × ℝ)) :
    Convex ℝ (dualFeasible C) := by
  intro x hx y hy a b ha hb sum v hv
  simp only [map_add, map_smul, smul_eq_mul]
  calc
    a * v.1 x + b * v.1 y ≤ a * v.2 + b * v.2 :=
      add_le_add (mul_le_mul_of_nonneg_left (hx v hv) ha) (mul_le_mul_of_nonneg_left (hy v hv) hb)
    _ = v.2 := by rw [← add_mul, sum, one_mul]

private theorem closure_halfspace (C : ConvexCone ℝ ((E →L[ℝ] ℝ) × ℝ))
    (x : E) (hx : x ∈ dualFeasible C) {v : (E →L[ℝ] ℝ) × ℝ}
    (hv : v ∈ C.closure) : v.1 x ≤ v.2 := by
  let H : Set ((E →L[ℝ] ℝ) × ℝ) := {w | w.1 x ≤ w.2}
  have Hclosed : IsClosed H := isClosed_le
    (((ContinuousLinearMap.apply ℝ ℝ x).continuous).comp continuous_fst) continuous_snd
  exact (closure_minimal (show (C : Set _) ⊆ H from hx) Hclosed) hv

private def algebraicDualCLM [FiniteDimensional ℝ E] :
    Module.Dual ℝ E →ₗ[ℝ] (E →L[ℝ] ℝ) where
  toFun f := ⟨f, f.continuous_of_finiteDimensional⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem exists_dual_representation [FiniteDimensional ℝ E]
    (g : (E →L[ℝ] ℝ) →ₗ[ℝ] ℝ) : ∃ x : E, ∀ f : E →L[ℝ] ℝ, g f = f x := by
  let z := g.comp (algebraicDualCLM (E := E))
  refine ⟨(Module.evalEquiv ℝ E).symm z, fun f => ?_⟩
  exact (Module.apply_evalEquiv_symm_apply ℝ E f.toLinearMap z).symm

/-- The closure of the cone of upper bounds is exactly the epigraph of the support
function of its feasible level set. The projection onto directions is surjective. -/
theorem mem_supportCone_closure_iff [FiniteDimensional ℝ E]
    (C : ConvexCone ℝ ((E →L[ℝ] ℝ) × ℝ))
    (origin : (0 : (E →L[ℝ] ℝ) × ℝ) ∈ C)
    (vertical : (0, 1) ∈ C) (directions : ∀ f : E →L[ℝ] ℝ, ∃ r, (f, r) ∈ C)
    (f : E →L[ℝ] ℝ) (r : ℝ) :
    (f, r) ∈ C.closure ↔ ∀ x ∈ dualFeasible C, f x ≤ r := by
  refine ⟨fun hc x hx => closure_halfspace C x hx hc, ?_⟩
  intro bounded
  by_contra outside
  obtain ⟨g, u, outside_lt, inside_gt⟩ :=
    geometric_hahn_banach_point_closed C.closure.convex
      (by rw [ConvexCone.coe_closure]; exact isClosed_closure) outside
  have zeroC : (0 : (E →L[ℝ] ℝ) × ℝ) ∈ C.closure :=
    subset_closure origin
  have hu : u < 0 := by simpa using inside_gt 0 zeroC
  have nonneg (v : (E →L[ℝ] ℝ) × ℝ) (hv : v ∈ C.closure) : 0 ≤ g v := by
    by_contra! neg
    let s := (u - 1) / g v
    have hs : 0 < s := div_pos_of_neg_of_neg (by linarith) neg
    have ht := inside_gt (s • v) (C.closure.smul_mem hs hv)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ neg.ne] at ht
    linarith
  let fstMap : (E →L[ℝ] ℝ) →ₗ[ℝ] (E →L[ℝ] ℝ) × ℝ :=
    LinearMap.inl ℝ (E →L[ℝ] ℝ) ℝ
  obtain ⟨x, hx⟩ := exists_dual_representation (g.toLinearMap.comp fstMap)
  let c := g (0, 1)
  have hc : 0 ≤ c := nonneg (0, 1) (subset_closure vertical)
  have eval (a : E →L[ℝ] ℝ) (b : ℝ) : g (a, b) = a x + c * b := by
    have split : (a, b) = (a, 0) + b • ((0, 1) : (E →L[ℝ] ℝ) × ℝ) := by simp
    have eq : g (a, 0) = a x := hx a
    rw [split, map_add, map_smul, eq, smul_eq_mul, mul_comm]
  have neg : g (f, r) < 0 := outside_lt.trans hu
  rw [eval] at neg
  by_cases pos : 0 < c
  · let y := (-c)⁻¹ • x
    have hy : y ∈ dualFeasible C := by
      rintro ⟨a, b⟩ hab
      have h := nonneg (a, b) (subset_closure hab)
      rw [eval] at h
      change a ((-c)⁻¹ • x) ≤ b
      rw [map_smul, smul_eq_mul, inv_neg, neg_mul, ← div_eq_inv_mul]
      apply neg_le.mp
      exact (le_div_iff₀ pos).mpr (by linarith)
    have hy' := bounded y hy
    change f ((-c)⁻¹ • x) ≤ r at hy'
    rw [map_smul, smul_eq_mul, inv_neg, neg_mul, ← div_eq_inv_mul] at hy'
    have h := (le_div_iff₀ pos).mp (neg_le.mp hy')
    linarith
  · have zero : c = 0 := le_antisymm (le_of_not_gt pos) hc
    obtain ⟨s, ok⟩ := directions f
    have h := nonneg (f, s) (subset_closure ok)
    rw [eval] at h
    rw [zero, zero_mul, add_zero] at neg h
    exact h.not_gt neg

end

end WignerDilation.OperatorProofs
