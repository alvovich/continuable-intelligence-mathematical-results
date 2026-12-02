import AdiabaticPositivity.SemigroupCriterion

/-! # Sufficiency of the actual compressed Choi generator tests -/

namespace AdiabaticPositivity

open Matrix Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

variable {I : Type*} {d : I → Type*}
variable [Fintype I] [DecidableEq I] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]

/-- The actual reset endomorphism for the faithful maximally mixed state. -/
noncomputable def referenceReset : BlockEnd d :=
  LinearMap.toContinuousLinearMap (blockReset (mixedState (e := d)))

theorem choi_referenceReset (i j : I) :
    choiComponent i j (referenceReset (d := d)) =
      ((totalDim d : ℝ)⁻¹) • 1 := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  change choi (component (blockReset (d := d) (mixedState (e := d))) i j) = _
  rw [choi_mixed_component]
  congr 1
  exact (show Complex.ofReal ((totalDim d : ℝ)⁻¹) = (totalDim d : ℂ)⁻¹ by simp).symm

theorem choiComponent_real_smul (i j : I) (a : ℝ) (G : BlockEnd d) :
    choiComponent i j (a • G) = a • choiComponent i j G :=
  (choiComponent (d := d) i j).map_smul_of_tower a G

set_option maxHeartbeats 750000 in
-- Finite families of heterogeneous matrix coordinates elaborate several scalar restrictions.
theorem generator_regularized_shift_cp (G : BlockEnd d) (hG : GeneratorTests G)
    (hDim : 0 < totalDim d) (ε : ℝ) (he : 0 < ε) :
    ∃ shift : ℝ, 0 ≤ shift ∧
      BlockCP (G + ε • referenceReset (d := d) + shift • (1 : BlockEnd d)).toLinearMap := by
  let r : ℝ := (totalDim d : ℝ)⁻¹
  have hr : 0 < r := inv_pos.mpr (by exact_mod_cast hDim)
  have diagonal_shift (i : I) : ∃ s : ℝ, 0 ≤ s ∧
      (choiComponent i i (G + ε • referenceReset (d := d) + s • (1 : BlockEnd d))).PosSemidef := by
    let n := Fintype.card (d i)
    by_cases hn : n = 0
    · have : IsEmpty (d i) := Fintype.card_eq_zero_iff.mp hn
      refine ⟨0, le_rfl, ?_⟩
      simpa only [Subsingleton.elim (choiComponent i i _) 0] using
        (Matrix.PosSemidef.zero : (0 : Matrix (d i × d i) (d i × d i) ℂ).PosSemidef)
    obtain ⟨s, hs, h⟩ := psd_after_shift_on_complement (choiComponent i i G)
      identityComplement identityProjection (hG.2.1 i i)
      identityComplement_hermitian identityProjection_hermitian
      identityComplement_idempotent identityProjection_idempotent complement_mul_projection
      (sub_add_cancel 1 identityProjection) (hG.2.2.2 i) (mul_pos he hr)
    have hnc : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    refine ⟨s/n, div_nonneg hs (by positivity), ?_⟩
    simp only [map_add, choiComponent_real_smul, choi_referenceReset,
      choiComponent_one_diag]
    rw [← card_smul_identityProjection, smul_smul, smul_smul]
    rw [show (Fintype.card (d i) : ℝ) = (n : ℝ) by rfl, div_mul_cancel₀ _ hnc]
    exact h
  choose s hsn hsp using diagonal_shift
  let shift : ℝ := ∑ i, s i
  have hshift : 0 ≤ shift := Finset.sum_nonneg (fun i _ => hsn i)
  refine ⟨shift, hshift, (blockCP_iff_choi _).2 ?_⟩
  intro i j
  change (choiComponent i j (G + ε • referenceReset (d := d) + shift • (1 : BlockEnd d))).PosSemidef
  by_cases hij : j = i
  · subst j
    have hsi : s i ≤ shift := Finset.single_le_sum (fun i _ => hsn i) (Finset.mem_univ i)
    have hid : (choiComponent (d := d) i i 1).PosSemidef := by
      exact (blockCP_iff_choi _).1 BlockCP.id i i
    have hp := (hsp i).add (hid.smul (sub_nonneg.mpr hsi))
    convert hp using 1
    simp only [map_add, choiComponent_real_smul]
    module
  · simp only [map_add, choiComponent_real_smul, choi_referenceReset,
      choiComponent_one_offDiag hij, smul_zero, add_zero]
    exact (hG.2.2.1 i j hij).add (Matrix.PosSemidef.one.smul hr.le |>.smul he.le)

theorem exp_of_identity_shift {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (G : R) (t s : ℝ) :
    NormedSpace.exp (t • G) =
      Real.exp (-(t*s)) • NormedSpace.exp (t • (G + s • (1 : R))) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ R
  have hsum : (algebraMap ℝ R) (-(t*s)) + t • (G + s • (1 : R)) = t • G := by
    rw [Algebra.algebraMap_eq_smul_one]
    module
  have hc := Algebra.commute_algebraMap_left (-(t*s)) (t • (G + s • (1 : R)))
  have hm := NormedSpace.map_exp (algebraMap ℝ R) (algebraMapCLM ℝ R).continuous (-(t*s))
  rw [← hsum, NormedSpace.exp_add_of_commute hc, ← hm, ← Real.exp_eq_exp_ℝ,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

set_option maxHeartbeats 750000 in
-- The exponential uses the finite direct-sum Banach algebra instance at several stages.
theorem generatorTests_suffice (G : BlockEnd d) (hG : GeneratorTests G) :
    IsCPTPSemigroupGenerator G := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (BlockEnd d)
  intro t ht
  refine ⟨?_, exp_preserves_trace_of_annihilating G hG.1 t⟩
  by_cases hDim : 0 < totalDim d
  · have hlim : Tendsto (fun ε : ℝ => NormedSpace.exp (t • (G + ε • referenceReset (d := d))))
        (𝓝[>] 0) (𝓝 (NormedSpace.exp (t • G))) := by
      have hc : Continuous (fun ε : ℝ => NormedSpace.exp (t • (G + ε • referenceReset (d := d)))) :=
        (NormedSpace.exp_continuous (𝔸 := BlockEnd d)).comp (show
          Continuous (fun ε : ℝ => t • (G + ε • referenceReset (d := d))) by fun_prop)
      have hlim := (hc.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have he : NormedSpace.exp (t • (G + (0 : ℝ) • referenceReset (d := d))) =
          NormedSpace.exp (t • G) := by
        have hzero : (0 : ℝ) • (referenceReset (d := d) : BlockEnd d) = 0 := by
          apply ContinuousLinearMap.ext
          intro x
          funext i a b
          change (0 : ℝ) • (referenceReset (d := d) x i a b) = (0 : ℂ)
          exact zero_smul ℝ _
        exact congrArg (fun X : BlockEnd d => NormedSpace.exp (t • X))
          ((congrArg (fun X : BlockEnd d => G + X) hzero).trans (add_zero G))
      exact he ▸ hlim
    apply (isClosed_blockCP (d := d)).mem_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨s, -, hc⟩ := generator_regularized_shift_cp G hG hDim ε hε
    rw [exp_of_identity_shift (G + ε • referenceReset (d := d)) t s]
    exact (exp_blockCP _ hc ht).smul (Real.exp_pos _).le
  · have hzero : totalDim d = 0 := Nat.eq_zero_of_not_pos hDim
    have hdim (i : I) : Fintype.card (d i) = 0 := by
      apply Nat.eq_zero_of_le_zero
      calc
        _ ≤ totalDim d := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = 0 := hzero
    have hEmpty (i : I) : IsEmpty (d i) := Fintype.card_eq_zero_iff.mp (hdim i)
    have : Subsingleton (BlockAlg d) := ⟨fun a b => funext fun i =>
      Matrix.ext fun u v => (hEmpty i).false u |>.elim⟩
    rw [Subsingleton.elim (NormedSpace.exp (t • G)) 1]
    exact BlockCP.id

/-- Equivalence for the original actual forward-time trace-preserving semigroup. -/
theorem generatorTests_iff_cptpSemigroup (G : BlockEnd d) :
    GeneratorTests G ↔ IsCPTPSemigroupGenerator G :=
  ⟨generatorTests_suffice G, tests_of_cptpSemigroup G⟩

end AdiabaticPositivity
