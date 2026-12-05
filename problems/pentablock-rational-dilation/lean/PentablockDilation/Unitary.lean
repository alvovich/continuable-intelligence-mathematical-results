import PentablockDilation.Boundary
import PentablockDilation.Spectrum

/-!
# Pentablock unitaries

The definition through the joint spectrum is equivalent to operator relations ([PT], Theorem 4.2).
-/

set_option autoImplicit false

open Set
open scoped ComplexConjugate

namespace PentablockDilation

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A tuple of commuting normal operators with joint spectrum in a nonempty set `X` has `X` as a
spectral set ([PT], Proposition 2.1). -/
theorem isSpectralSet_of_isNormalTupleIn {d : ℕ} {X : Set (Fin d → ℂ)} (hX : X.Nonempty)
    {N : Fin d → (H →L[ℂ] H)} (hN : IsNormalTupleIn X N) : IsSpectralSet X N := by
  obtain ⟨hc, hn, hs⟩ := hN
  intro p C hC
  have hC0 : 0 ≤ C := by
    obtain ⟨z, hz⟩ := hX
    exact (norm_nonneg _).trans (hC z hz)
  let _ : CommCStarAlgebra (starAlg N) := commStarAlg hc hn
  let x : starAlg N := polyEval (gen N) p
  have hx : (x : H →L[ℂ] H) = polyEval N p := map_polyEval (starAlg N).toSubalgebra.val (gen N) p
  rw [← hx]
  change ‖x‖ ≤ C
  rw [← (gelfandTransform_isometry (starAlg N)).norm_map_of_map_zero (map_zero _) x,
    ContinuousMap.norm_le _ hC0]
  intro φ
  change ‖φ x‖ ≤ C
  let ψ : starAlg N →⋆ₐ[ℂ] ℂ :=
    { WeakDual.CharacterSpace.toAlgHom φ with map_star' := fun a => map_star φ a }
  have h1 : φ x = polyEval (fun i => ψ (gen N i)) p := map_polyEval ψ.toAlgHom (gen N) p
  rw [h1, polyEval_point]
  exact hC _ (hs (mem_jointSpectrum_of_character ψ))

/-- An operator relation between commuting normal operators holds as soon as it holds on the joint
spectrum; the case used is a relation among the generators and their adjoints. -/
theorem relations_of_jointSpectrum {N : Fin 3 → (H →L[ℂ] H)} (hN : IsNormalTupleIn bP N) :
    star (N 0) * N 0 + (4⁻¹ : ℂ) • (star (N 1) * N 1) = 1 ∧ star (N 2) * N 2 = 1 ∧
      N 1 = star (N 1) * N 2 := by
  obtain ⟨hc, hn, hs⟩ := hN
  have hb : ∀ φ : starAlg N →⋆ₐ[ℂ] ℂ, (fun i => φ (gen N i)) ∈ bP := fun φ =>
    hs (mem_jointSpectrum_of_character φ)
  refine ⟨?_, ?_, ?_⟩
  · have h := eq_zero_of_forall_character hc hn
      (star (gen N 0) * gen N 0 + (4⁻¹ : ℂ) • (star (gen N 1) * gen N 1) - 1) fun φ => by
        obtain ⟨h1, -, -⟩ := hb φ
        simp only [map_sub, map_add, map_smul, map_mul, map_star, map_one, smul_eq_mul]
        rw [RCLike.star_def, Complex.conj_mul', Complex.conj_mul']
        have : (‖φ (gen N 0)‖ ^ 2 + ‖φ (gen N 1)‖ ^ 2 / 4 : ℂ) = 1 := by exact_mod_cast h1
        linear_combination this
    exact sub_eq_zero.1 (congrArg Subtype.val h)
  · have h := eq_zero_of_forall_character hc hn (star (gen N 2) * gen N 2 - 1) fun φ => by
        obtain ⟨-, h2, -⟩ := hb φ
        simp only [map_sub, map_mul, map_star, map_one]
        rw [RCLike.star_def, Complex.conj_mul', h2]
        simp
    exact sub_eq_zero.1 (congrArg Subtype.val h)
  · have h := eq_zero_of_forall_character hc hn (gen N 1 - star (gen N 1) * gen N 2) fun φ => by
        obtain ⟨-, -, h3⟩ := hb φ
        simp only [map_sub, map_mul, map_star]
        rw [RCLike.star_def, sub_eq_zero]
        exact h3
    exact sub_eq_zero.1 (congrArg Subtype.val h)

theorem jointSpectrum_subset_of_relations {N : Fin 3 → (H →L[ℂ] H)}
    (hc : ∀ i j, Commute (N i) (N j)) (hn : ∀ i, IsStarNormal (N i))
    (h1 : star (N 0) * N 0 + (4⁻¹ : ℂ) • (star (N 1) * N 1) = 1) (h2 : star (N 2) * N 2 = 1)
    (h3 : N 1 = star (N 1) * N 2) : jointSpectrum N ⊆ bP := by
  intro l hl
  rw [jointSpectrum_eq_jointSpectrumIn_star hc hn] at hl
  obtain ⟨φ, hφ⟩ := exists_character_of_mem hc hn hl
  have g1 : star (gen N 0) * gen N 0 + (4⁻¹ : ℂ) • (star (gen N 1) * gen N 1) = 1 := Subtype.ext h1
  have g2 : star (gen N 2) * gen N 2 = 1 := Subtype.ext h2
  have g3 : gen N 1 = star (gen N 1) * gen N 2 := Subtype.ext h3
  have k1 := congrArg φ g1
  have k2 := congrArg φ g2
  have k3 := congrArg φ g3
  simp only [map_add, map_smul, map_mul, map_star, map_one, smul_eq_mul, hφ, RCLike.star_def,
    Complex.conj_mul'] at k1 k2 k3
  refine ⟨?_, ?_, k3⟩
  · have : ((‖l 0‖ ^ 2 + 4⁻¹ * ‖l 1‖ ^ 2 : ℝ) : ℂ) = 1 := by push_cast; exact k1
    have := Complex.ofReal_eq_one.1 this
    linarith
  · have : ((‖l 2‖ ^ 2 : ℝ) : ℂ) = 1 := by push_cast; exact k2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (Complex.ofReal_eq_one.1 this)

/-- Pentablock unitaries, as defined in the statement, are the commuting normal triples `(A, S, P)`
with `A*A + S*S / 4 = 1`, `P*P = 1` and `S = S*P` ([PT], Theorem 4.2). -/
theorem isUnitaryOf_pentablock_iff {N : Fin 3 → (H →L[ℂ] H)} :
    IsUnitaryOf pentablock N ↔ (∀ i j, Commute (N i) (N j)) ∧ (∀ i, IsStarNormal (N i)) ∧
      star (N 0) * N 0 + (4⁻¹ : ℂ) • (star (N 1) * N 1) = 1 ∧ star (N 2) * N 2 = 1 ∧
        N 1 = star (N 1) * N 2 := by
  rw [IsUnitaryOf, distinguishedBoundary_pentablock]
  refine ⟨fun h => ⟨h.1, h.2.1, relations_of_jointSpectrum h⟩, fun ⟨hc, hn, h1, h2, h3⟩ =>
    ⟨hc, hn, jointSpectrum_subset_of_relations hc hn h1 h2 h3⟩⟩

end PentablockDilation
