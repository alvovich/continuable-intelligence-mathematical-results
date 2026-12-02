import ToricDualSextics.AtomicDimension
import ToricDualSextics.DecisionCertificate
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # The dimension bound and executable decision for the exact dual cone -/

open Set Function Module
open scoped BigOperators Matrix.Norms.Elementwise

namespace ToricDualSextics

open SparseMomentExtension

private theorem atomFunctional_span_le :
    finrank ℝ (Submodule.span ℝ atomFunctionals) ≤ 46 := by
  have h : atomFunctionals = matrixFunctionalLinear '' (liftedAtom '' unitLocus) := by
    rw [Set.image_image]
    rfl
  rw [h, ← Submodule.map_span, ← dimension_lifted_atom_span]
  exact Submodule.finrank_map_le _ _

private theorem unitFunctional {l : Mat →L[ℝ] ℝ} (h : l ∈ atomFunctionals) :
    l (asMat 1) = 1 := by
  obtain ⟨p, hp, rfl⟩ := h
  exact matrixFunctional_apply_unit p hp

private theorem linearIndependent_of_atoms {ι : Type} [Finite ι]
    {z : ι → Mat →L[ℝ] ℝ} (h : range z ⊆ atomFunctionals)
    (hi : AffineIndependent ℝ z) : LinearIndependent ℝ z := by
  classical
  let := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro w hw i
  let unit := (topDualPairing ℝ Mat).flip.toContPerfPair (asMat 1)
  have hsum := congrArg unit hw
  have hone (j : ι) : unit (z j) = 1 := unitFunctional (h (mem_range_self j))
  simp only [map_sum, map_smul, hone, smul_eq_mul, mul_one, map_zero] at hsum
  exact hi.eq_zero_of_sum_eq_zero hsum hw i (Finset.mem_univ _)

private theorem bounded_atoms {l : Mat →L[ℝ] ℝ} (hl : l ∈ liftedDualCone) :
    ∃ w : Fin 46 → ℝ, ∃ p : Fin 46 → Coords ℝ,
      (∀ k, 0 ≤ w k) ∧ (∀ k, p k ∈ unitLocus) ∧
      (∑ k, w k • matrixFunctional (liftedAtom (p k))) = l := by
  classical
  have hn : atomFunctionals.Nonempty := ⟨_, ⟨tailUnit, tailUnit_mem, rfl⟩⟩
  obtain ⟨c, z, hc, hz, hcEq⟩ :=
    (mem_conic_iff_scaling_convexHull atomFunctionals hn).mp hl
  obtain ⟨I, _, vals, w, hvals, hi, hw, _, hsum⟩ :=
    eq_pos_convex_span_of_mem_convexHull hz
  have hd : Fintype.card I ≤ 46 :=
    ((linearIndependent_iff_card_le_finrank_span.mp (linearIndependent_of_atoms hvals hi)).trans
      (Submodule.finrank_mono (Submodule.span_mono hvals))).trans atomFunctional_span_le
  have hpExists (i : I) := hvals (mem_range_self i)
  choose p hp hval using hpExists
  let e : I ↪ Fin 46 := (Fintype.equivFin I).toEmbedding.trans
    ⟨Fin.castLE hd, Fin.castLE_injective hd⟩
  let w' := extend e (fun i ↦ c * w i) (fun _ ↦ 0)
  let p' := extend e p (fun _ ↦ tailUnit)
  have hwe (i : I) : w' (e i) = c * w i :=
    e.injective.extend_apply _ _ i
  have hpe (i : I) : p' (e i) = p i :=
    e.injective.extend_apply _ _ i
  have hw0 (k : Fin 46) (hk : ¬∃ i, e i = k) : w' k = 0 :=
    extend_apply' _ _ k hk
  refine ⟨w', p', ?_, ?_, ?_⟩
  · intro k
    by_cases hk : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := hk
      rw [hwe]
      exact mul_nonneg hc (hw i).le
    · rw [hw0 k hk]
  · intro k
    by_cases hk : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := hk
      rw [hpe]
      exact hp i
    · rw [show p' k = tailUnit from extend_apply' p _ k hk]
      exact tailUnit_mem
  · rw [← Finset.sum_subset (s₁ := Finset.univ.map e) (Finset.subset_univ _)
      (f := fun k ↦ w' k • matrixFunctional (liftedAtom (p' k))) (by
        intro k _ hk
        rw [hw0 k (by simpa using hk), zero_smul])]
    rw [Finset.sum_map, ← hcEq, ← hsum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hv : matrixFunctional (liftedAtom (p i)) = vals i := hval i
      rw [hwe, hpe, hv, mul_smul]

/-- Positivity is equivalent to the original certificate with at most 46 atoms. -/
theorem dualC4_iff_atomic46 (L : Form →ₗ[ℝ] ℝ) :
    InDualC4 L ↔ Atomic46 (momentMatrix L) := by
  constructor
  · intro h
    obtain ⟨w, p, hw, hp, hs⟩ := bounded_atoms ((dualC4_iff_liftedDualCone L).mp h)
    let M : Mat := ∑ k, w k • liftedAtom (p k)
    have hM : M = asMat (momentMatrix L) := by
      apply matrixFunctional_injective
      change matrixFunctionalLinear M = _
      rw [show M = ∑ k, w k • liftedAtom (p k) from rfl, map_sum]
      simp_rw [map_smul]
      exact hs
    refine ⟨w, p, hw, hp, fun i j ↦ ?_⟩
    change asMat (momentMatrix L) i j = _
    rw [← hM]
    simp [M, liftedAtom]
  · rintro ⟨w, p, hw, hp, hm⟩
    exact atom_certificate L w p hw (fun k ↦ (hp k).1) hm

open RealAlgebraicEffective in
/-- The real-algebraic decision computes membership in the original dual cone. -/
theorem decideDualC4_correct (L : Form →ₗ[ℝ] ℝ)
    (m : Fin 10 → Fin 10 → AlgebraicCode.Code)
    (hm : ∀ i j, AlgebraicCode.value (m i j) = momentMatrix L i j) :
    decideAtomic46 m = true ↔ InDualC4 L := by
  rw [decideAtomic46_correct, dualC4_iff_atomic46]
  have he : (Matrix.of fun i j => AlgebraicCode.value (m i j)) = momentMatrix L :=
    Matrix.ext hm
  rw [he]

open RealAlgebraicEffective in
/-- Every algebraic input matrix admits the executable representation. -/
theorem exists_algebraic_dual_decision (L : Form →ₗ[ℝ] ℝ)
    (h : ∀ i j, IsAlgebraic ℚ (momentMatrix L i j)) :
    ∃ m : Fin 10 → Fin 10 → AlgebraicCode.Code,
      (∀ i j, AlgebraicCode.value (m i j) = momentMatrix L i j) ∧
      (decideAtomic46 m = true ↔ InDualC4 L) := by
  choose m hm using fun i j ↦ AlgebraicCoverage.code_complete _ (h i j)
  exact ⟨m, hm, decideDualC4_correct L m hm⟩

end ToricDualSextics
