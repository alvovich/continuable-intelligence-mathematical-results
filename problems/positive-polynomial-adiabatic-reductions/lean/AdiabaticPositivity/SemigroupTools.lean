import AdiabaticPositivity.BlockChannels
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Closedness and semigroup operations for direct-sum channel positivity -/

namespace AdiabaticPositivity

open Matrix Set Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

theorem isClosed_matrixPSD {n : Type*} [Finite n] :
    IsClosed {X : Matrix n n ℂ | X.PosSemidef} := by
  let := Fintype.ofFinite n
  have he : {X : Matrix n n ℂ | X.PosSemidef} =
      {X : Matrix n n ℂ | Xᴴ = X} ∩
        ⋂ x : n → ℂ, {X : Matrix n n ℂ | 0 ≤ star x ⬝ᵥ (X *ᵥ x)} := by
    ext X
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, posSemidef_iff_dotProduct_mulVec]
    rfl
  rw [he]
  refine (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_iInter fun x => isClosed_le continuous_const ?_)
  exact continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)

private theorem derivative_mem_positive_cone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsClosed S) (hsmul : ∀ (x : E), x ∈ S → ∀ r ≥ (0 : ℝ), r • x ∈ S)
    {f : ℝ → E} {D : E} (hd : HasDerivAt f D 0) (h0 : f 0 = 0)
    (hpos : ∀ t > 0, f t ∈ S) : D ∈ S := by
  apply hS.mem_of_tendsto (f := fun t : ℝ => t⁻¹ • f t) (b := 𝓝[>] 0)
  · simpa only [zero_add, h0, sub_zero] using hd.tendsto_slope_zero_right
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hsmul _ (hpos t ht) _ (inv_nonneg.mpr (le_of_lt ht))

variable {I : Type*} {d : I → Type*}

theorem blockAmplify_comp {J K k : Type*} {e : J → Type*} {f : K → Type*}
    (U : BlockAlg e →ₗ[ℂ] BlockAlg f) (V : BlockAlg d →ₗ[ℂ] BlockAlg e)
    (X : (i : I) → Matrix (k × d i) (k × d i) ℂ) (l : K) :
    blockAmplify (U.comp V) X l = blockAmplify U (blockAmplify V X) l := by
  ext ⟨a,b⟩ ⟨c,d'⟩
  rfl

theorem BlockCP.comp {J K : Type*} {e : J → Type*} {f : K → Type*}
    {U : BlockAlg e →ₗ[ℂ] BlockAlg f} {V : BlockAlg d →ₗ[ℂ] BlockAlg e}
    (hU : BlockCP U) (hV : BlockCP V) : BlockCP (U.comp V) := by
  intro s X hX j
  rw [blockAmplify_comp]
  exact hU _ _ (hV _ _ hX) j

theorem BlockCP.id : BlockCP (LinearMap.id : BlockAlg d →ₗ[ℂ] BlockAlg d) := by
  intro s X hX i
  exact hX i

theorem BlockCP.zero : BlockCP (0 : BlockAlg d →ₗ[ℂ] BlockAlg d) := by
  intro s X hX i
  exact Matrix.PosSemidef.zero

theorem BlockCP.add {J : Type*} {e : J → Type*} {U V : BlockAlg d →ₗ[ℂ] BlockAlg e}
    (hU : BlockCP U) (hV : BlockCP V) : BlockCP (U + V) := by
  intro s X hX i
  exact (hU _ _ hX i).add (hV _ _ hX i)

theorem BlockCP.smul {J : Type*} {e : J → Type*} {U : BlockAlg d →ₗ[ℂ] BlockAlg e}
    (hU : BlockCP U) {t : ℝ} (ht : 0 ≤ t) : BlockCP (t • U) := by
  intro s X hX i
  exact (hU _ _ hX i).smul ht

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]

abbrev BlockEnd (d : I → Type*) [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] :=
  BlockAlg d →L[ℂ] BlockAlg d

/-- Continuous linear Choi component map on the finite-dimensional endomorphism algebra. -/
noncomputable def choiComponent (i j : I) :
    BlockEnd d →L[ℂ] Matrix (d i × d j) (d i × d j) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun U => choi (component U.toLinearMap i j)
      map_add' := by
        intros
        ext
        rfl
      map_smul' := by
        intros
        ext
        rfl }

omit [DecidableEq I] in
set_option linter.unusedFintypeInType false in
theorem isClosed_blockCP :
    IsClosed {U : BlockEnd d | BlockCP U.toLinearMap} := by
  classical
  have he : {U : BlockEnd d | BlockCP U.toLinearMap} =
      ⋂ i, ⋂ j, (choiComponent (d := d) i j) ⁻¹' {X | X.PosSemidef} := by
    ext U
    simp only [mem_ofPred_eq, blockCP_iff_choi, mem_iInter, mem_preimage]
    rfl
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_matrixPSD.preimage (choiComponent (d := d) i j).continuous

set_option maxHeartbeats 400000 in
-- The nested scalar restriction and exponential instances need extra elaboration.
/-- One-sided differentiation of a continuous linear test of the exponential minus identity. -/
theorem exp_derivative_mem_positive_cone {E F : Type*} [NormedRing E]
    [NormedAlgebra ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E) (T : E →L[ℝ] F) {S : Set F} (hS : IsClosed S)
    (hsmul : ∀ (x : F), x ∈ S → ∀ r ≥ (0 : ℝ), r • x ∈ S)
    (hpos : ∀ t > (0 : ℝ), T (NormedSpace.exp (t • G)) - T 1 ∈ S) :
    T G ∈ S := by
  have dG : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • G)) G 0 := by
    simpa using hasDerivAt_exp_smul_const G (0 : ℝ)
  have dt : HasDerivAt (fun t : ℝ => T (NormedSpace.exp (t • G))) (T G) 0 :=
    T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) dG
  exact derivative_mem_positive_cone hS hsmul (dt.sub_const _) (by simp) hpos

omit [DecidableEq I] in
set_option linter.unusedFintypeInType false in
/-- Exponentiating an actual CP endomorphism with nonnegative time gives CP. -/
theorem exp_blockCP (G : BlockEnd d) (hG : BlockCP G.toLinearMap) {t : ℝ} (ht : 0 ≤ t) :
    BlockCP (NormedSpace.exp (t • G)).toLinearMap := by
  have hp : ∀ n : ℕ, BlockCP ((t • G) ^ n).toLinearMap := by
    intro n
    induction n with
    | zero => exact BlockCP.id
    | succ n ih =>
      rw [pow_succ]
      exact ih.comp (hG.smul ht)
  rw [show NormedSpace.exp (t • G) =
      ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • (t • G) ^ n by
      rw [NormedSpace.exp_eq_tsum ℝ]]
  apply isClosed_blockCP.mem_of_tendsto (b := atTop)
    ((NormedSpace.expSeries_summable' (t • G)).hasSum.tendsto_sum_nat)
  filter_upwards with n
  change BlockCP (∑ i ∈ Finset.range n, ((i.factorial : ℝ)⁻¹) • (t • G) ^ i :
      BlockEnd d).toLinearMap
  induction n with
  | zero => exact BlockCP.zero
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact ih.add ((hp _).smul (inv_nonneg.mpr (by positivity)))

end AdiabaticPositivity
