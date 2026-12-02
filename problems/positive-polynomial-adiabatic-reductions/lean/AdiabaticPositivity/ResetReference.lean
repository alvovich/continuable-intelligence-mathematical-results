import AdiabaticPositivity.BlockChannels

/-! # Constructing the strict trace-preserving reset reference -/

namespace AdiabaticPositivity

open Matrix
open scoped MatrixOrder ComplexOrder

variable {I J : Type*} {d : I → Type*} {e : J → Type*}
variable [Fintype I] [DecidableEq I] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]

/-- Total dimension of the block representation's underlying Hilbert space. -/
def totalDim [Fintype J] (w : J → Type*) [∀ j, Fintype (w j)] : ℕ :=
  ∑ j, Fintype.card (w j)

omit [Fintype I] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] in
theorem component_sub (U V : BlockAlg d →ₗ[ℂ] BlockAlg e) (i : I) (j : J) :
    component (U - V) i j = component U i j - component V i j := by
  ext X a b
  rfl

omit [Fintype I] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] in
theorem component_id_of_ne {i j : I} (h : j ≠ i) :
    component (LinearMap.id : BlockAlg d →ₗ[ℂ] BlockAlg d) i j = 0 := by
  ext X a b
  rw [component_apply, LinearMap.id_apply, Pi.single_eq_of_ne h]
  rfl

omit [Fintype I] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] in
theorem component_id_same (i : I) :
    component (LinearMap.id : BlockAlg d →ₗ[ℂ] BlockAlg d) i i = LinearMap.id := by
  ext X a b
  simp

/-- Maximally mixed state in a nonzero direct sum, with scalar normalized by the total dimension. -/
noncomputable def mixedState [Fintype J] [∀ j, Fintype (e j)] [∀ j, DecidableEq (e j)] :
    BlockAlg e := fun _ => (totalDim e : ℂ)⁻¹ • 1

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] in
theorem totalTrace_mixedState [Fintype J] [∀ j, Fintype (e j)] [∀ j, DecidableEq (e j)]
    (h : 0 < totalDim e) : totalTrace (mixedState (e := e)) = 1 := by
  rw [totalTrace_apply]
  simp only [mixedState, trace_smul, trace_one, smul_eq_mul, ← Finset.mul_sum]
  rw [show (∑ j, (Fintype.card (e j) : ℂ)) = (totalDim e : ℂ) by simp [totalDim]]
  exact inv_mul_cancel₀ (by exact_mod_cast h.ne')

theorem choi_mixed_component [Fintype J] [∀ j, Fintype (e j)] [∀ j, DecidableEq (e j)]
    (i : I) (j : J) :
    choi (component (blockReset (d := d) (mixedState (e := e))) i j) =
      (totalDim e : ℂ)⁻¹ • 1 := by
  rw [reset_component]
  exact choi_reset _ rfl

/-- Literal trace-preserving reset, completely positive and with a common strict Choi margin. -/
theorem strict_channel_reference [Fintype J] [∀ j, Fintype (e j)] [∀ j, DecidableEq (e j)]
    (h : 0 < totalDim e) :
    ∃ D : BlockAlg d →ₗ[ℂ] BlockAlg e, BlockCP D ∧
      (∀ X, totalTrace (D X) = totalTrace X) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ i j,
        c • (1 : Matrix (d i × e j) (d i × e j) ℂ) ≤ choi (component D i j) := by
  let D := blockReset (d := d) (mixedState (e := e))
  have hD (i : I) (j : J) := choi_mixed_component (d := d) (e := e) i j
  have hpos : 0 < (totalDim e : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast h)
  refine ⟨D, (blockCP_iff_choi D).2 ?_, blockReset_preserves_trace _ (totalTrace_mixedState h),
    (totalDim e : ℝ)⁻¹, hpos, ?_⟩
  · intro i j
    rw [hD]
    have hnonneg : (0 : ℝ) ≤ (totalDim e : ℝ)⁻¹ := hpos.le
    have eq : Complex.ofReal ((totalDim e : ℝ)⁻¹) = (totalDim e : ℂ)⁻¹ := by simp
    apply (Matrix.PosSemidef.one (R := ℂ) (n := d i × e j)).smul (α := ℂ)
    rw [← eq]
    exact_mod_cast hnonneg
  · intro i j
    rw [hD]
    have heq : Complex.ofReal ((totalDim e : ℝ)⁻¹) = (totalDim e : ℂ)⁻¹ := by simp
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact le_of_eq (congrArg (fun z : ℂ => z • (1 : Matrix (d i × e j) (d i × e j) ℂ)) heq)

/-- The faithful reset generator, given on the actual direct sum of matrix algebras. -/
noncomputable def resetGenerator : BlockAlg d →ₗ[ℂ] BlockAlg d :=
  blockReset (mixedState (e := d)) - LinearMap.id

omit [DecidableEq I] in
theorem trace_resetGenerator (h : 0 < totalDim d) (X : BlockAlg d) :
    totalTrace (resetGenerator X) = 0 := by
  change totalTrace (blockReset (mixedState (e := d)) X - X) = 0
  rw [map_sub, blockReset_preserves_trace _ (totalTrace_mixedState h), sub_self]

theorem choi_resetGenerator_offDiag {i j : I} (h : j ≠ i) :
    choi (component (resetGenerator (d := d)) i j) = (totalDim d : ℂ)⁻¹ • 1 := by
  rw [resetGenerator, component_sub, component_id_of_ne h, sub_zero, choi_mixed_component]

theorem choi_resetGenerator_diag {k : Type*} [DecidableEq k]
    (i : I) (U : Matrix k (d i × d i) ℂ) (hU : U * Uᴴ = 1)
    (hΩ : U *ᵥ (omega : d i × d i → ℂ) = 0) :
    U * choi (component (resetGenerator (d := d)) i i) * Uᴴ =
      (totalDim d : ℂ)⁻¹ • 1 := by
  rw [resetGenerator, component_sub, component_id_same, reset_component]
  exact compressed_reset U hU hΩ _

end AdiabaticPositivity
