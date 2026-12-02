import AdiabaticPositivity.SemigroupSufficiency
import AdiabaticPositivity.ProjectedRepair

/-! # Polynomial completion of actual direct-sum semigroup generator jets -/

namespace AdiabaticPositivity

open Matrix Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

variable {I : Type*} {d : I → Type*}
variable [Fintype I] [DecidableEq I] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]

/-- Trace-annihilating reset direction for the real generator jet. -/
noncomputable def referenceGenerator : BlockEnd d := referenceReset - 1

omit [DecidableEq I] in
theorem referenceGenerator_trace (h : 0 < totalDim d) (X : BlockAlg d) :
    totalTrace ((referenceGenerator (d := d)) X) = 0 := trace_resetGenerator h X

theorem choi_referenceGenerator_offDiag {i j : I} (h : j ≠ i) :
    choiComponent i j (referenceGenerator (d := d)) = ((totalDim d : ℝ)⁻¹) • 1 := by
  rw [referenceGenerator, map_sub, choiComponent_one_offDiag h, sub_zero, choi_referenceReset]

theorem choiComponent_one_psd (i j : I) : (choiComponent (d := d) i j 1).PosSemidef :=
  (blockCP_iff_choi _).1 BlockCP.id i j

theorem choi_referenceGenerator_hermitian (i j : I) :
    (choiComponent i j (referenceGenerator (d := d))).IsHermitian := by
  rw [referenceGenerator, map_sub, choi_referenceReset]
  exact (IsSelfAdjoint.smul (IsSelfAdjoint.all _) (IsSelfAdjoint.one _)).sub
    (choiComponent_one_psd (d := d) i j).1

theorem compressed_referenceGenerator (i : I) :
    compressedComponent i (referenceGenerator (d := d)) =
      ((totalDim d : ℝ)⁻¹) • identityComplement := by
  rw [referenceGenerator, map_sub, compressedComponent_one, sub_zero,
    compressedComponent_eq, choi_referenceReset, mul_smul_comm, Matrix.mul_one, smul_mul_assoc,
    identityComplement_idempotent]

theorem compression_support (G : BlockEnd d) (i : I) :
    identityComplement * compressedComponent i G * identityComplement =
      compressedComponent i G := by
  let Q := identityComplement (n := d i)
  let B := choiComponent i i G
  change Q * (Q*B*Q) * Q = Q*B*Q
  have hQ : Q*Q=Q := identityComplement_idempotent
  calc
    Q * (Q*B*Q) * Q = (Q*Q)*B*(Q*Q) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hQ]

private theorem analytic_homogeneous_jet {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℝ → E} {P : FormalMultilinearSeries ℝ ℝ E} (hF : HasFPowerSeriesAt F P 0)
    (T : E →L[ℝ] V) (h : ∀ᶠ t in 𝓝[Set.Ici 0] 0, T (F t) = 0)
    (p : ℕ) (t q : ℝ) (D : E) (hD : T D = 0) :
    T (jet P.coeff p t + q • D) = 0 := by
  have ht := analytic_affine_coeff hF T 0 h
  have hz := jet_constant_image P.coeff T.toLinearMap 0 ht.1 ht.2 p t
  rw [map_add, map_smul, show T (jet P.coeff p t) = 0 from hz, hD, smul_zero, add_zero]

private theorem analytic_psd_test_repair {F : ℝ → BlockEnd d}
    {P : FormalMultilinearSeries ℝ ℝ (BlockEnd d)}
    (hF : HasFPowerSeriesAt F P 0) (p : ℕ)
    (hC : ∀ᶠ t in 𝓝[Set.Ici 0] 0, GeneratorTests (F t)) (hDim : 0 < totalDim d) :
    ∃ a : ℝ, ∀ᶠ t in 𝓝[Set.Ici 0] 0,
      GeneratorTests (jet P.coeff p t + (a * t^(p+1)) • referenceGenerator (d := d)) := by
  let r : ℝ := (totalDim d : ℝ)⁻¹
  have hr : 0 < r := inv_pos.mpr (by exact_mod_cast hDim)
  let D : BlockEnd d := referenceGenerator (d := d)
  let off := {x : I × I // x.2 ≠ x.1}
  let repair (a t : ℝ) : BlockEnd d := jet P.coeff p t + (a*t^(p+1)) • D
  have hoff (x : off) :
      ∃ b : ℝ, 0 ≤ b ∧ ∀ a ≥ b, ∀ᶠ t in 𝓝[Set.Ici 0] 0,
        (choiComponent x.val.1 x.val.2 (repair a t)).PosSemidef := by
    let T := (choiComponent (d := d) x.val.1 x.val.2).restrictScalars ℝ
    obtain ⟨b, hb, h⟩ := eventually_additive_projection_repair hF p D T 1
      (IsSelfAdjoint.one _) (Matrix.one_mul _) (fun _ => by simp)
      (hC.mono fun _ ht => (ht.2.2.1 _ _ x.property).nonneg) r hr
      (choi_referenceGenerator_offDiag x.property)
    exact ⟨b, hb, fun a ha => (h a ha).mono fun _ ht => ht.posSemidef⟩
  have hdiag (i : I) :
      ∃ b : ℝ, 0 ≤ b ∧ ∀ a ≥ b, ∀ᶠ t in 𝓝[Set.Ici 0] 0,
        (compressedComponent i (repair a t)).PosSemidef := by
    let T := (compressedComponent (d := d) i).restrictScalars ℝ
    obtain ⟨b, hb, h⟩ := eventually_additive_projection_repair hF p D T _
      identityComplement_hermitian identityComplement_idempotent (fun G => compression_support G i)
      (hC.mono fun _ ht => (ht.2.2.2 i).nonneg) r hr (compressed_referenceGenerator i)
    exact ⟨b, hb, fun a ha => (h a ha).mono fun _ ht => ht.posSemidef⟩
  choose b _ hb using hoff
  choose c _ hc using hdiag
  obtain ⟨B, hB⟩ := (Set.finite_range b).bddAbove
  obtain ⟨C, hCe⟩ := (Set.finite_range c).bddAbove
  let a := max B C
  have hbo : ∀ᶠ t in 𝓝[Set.Ici 0] 0,
      ∀ x : off, (choiComponent x.val.1 x.val.2 (repair a t)).PosSemidef :=
    Filter.eventually_all.mpr fun x => hb x _ ((hB (Set.mem_range_self x)).trans (le_max_left _ _))
  have hbi : ∀ᶠ t in 𝓝[Set.Ici 0] 0, ∀ i, (compressedComponent i (repair a t)).PosSemidef :=
    Filter.eventually_all.mpr fun i =>
      hc i _ ((hCe (Set.mem_range_self i)).trans (le_max_right _ _))
  refine ⟨a, ?_⟩
  filter_upwards [hbo, hbi] with t htO htI
  refine ⟨?_, ?_, fun i j hij => htO ⟨(i,j), hij⟩, htI⟩
  · intro X
    let T := (traceFunctional X).restrictScalars ℝ
    exact analytic_homogeneous_jet hF T (hC.mono fun _ ht => ht.1 X) p t _
      D (referenceGenerator_trace hDim X)
  · intro i j
    let T := (choiComponent (d := d) i j).restrictScalars ℝ
    let L := (starL' ℝ).toContinuousLinearMap.comp T - T
    have hzero : ∀ᶠ t in 𝓝[Set.Ici 0] 0, L (F t) = 0 :=
      hC.mono fun _ ht => sub_eq_zero.mpr (ht.2.1 i j).eq
    exact sub_eq_zero.mp (analytic_homogeneous_jet hF L hzero p t _ D
      (sub_eq_zero.mpr (choi_referenceGenerator_hermitian (d := d) i j).eq))

omit [DecidableEq I] in
set_option linter.unusedFintypeInType false in
set_option maxHeartbeats 900000 in
-- Requires the finite-dimensional norms both on the jet and the exponential.
theorem cptp_generator_analytic_imp_polynomial {p : ℕ} {c : ℕ → BlockEnd d} :
    (∃ F : ℝ → BlockEnd d, ∃ P : FormalMultilinearSeries ℝ ℝ (BlockEnd d),
      HasFPowerSeriesAt F P 0 ∧ SameJet p P.coeff c ∧
      ∀ᶠ t in 𝓝[Set.Ici 0] 0, IsCPTPSemigroupGenerator (F t)) →
    (∃ x : ℕ → BlockEnd d, SameJet p x c ∧ (∀ k, p + 1 < k → x k = 0) ∧
      ∀ᶠ t in 𝓝[Set.Ici 0] 0, IsCPTPSemigroupGenerator (jet x (p+1) t)) := by
  classical
  rintro ⟨F, P, hF, hc, hs⟩
  have htests := hs.mono fun _ ht => tests_of_cptpSemigroup _ ht
  by_cases hDim : 0 < totalDim d
  · obtain ⟨a, ha⟩ := analytic_psd_test_repair hF p htests hDim
    let D : BlockEnd d := referenceGenerator (d := d)
    let H := a • D
    refine ⟨complete p P.coeff H,
      fun k hk => (complete_sameJet p P.coeff H k hk).trans (hc k hk),
      fun j hj => complete_zero p _ _ hj, ?_⟩
    filter_upwards [ha] with t ht
    apply generatorTests_suffice
    have he : jet (complete p P.coeff H) (p+1) t = jet P.coeff p t + (a*t^(p+1)) • D := by
      rw [← show a • (D + P.coeff 0 - P.coeff 0) = H by simp [H]]
      rw [← repair_eq_complete_jet P.coeff p (D+P.coeff 0) a t]
      simp [repaired]
    rwa [he]
  · have hz : totalDim d = 0 := Nat.eq_zero_of_not_pos hDim
    have hEmpty (i : I) : IsEmpty (d i) := by
      apply Fintype.card_eq_zero_iff.mp
      apply Nat.eq_zero_of_le_zero
      calc
        _ ≤ totalDim d := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = 0 := hz
    have : Subsingleton (BlockAlg d) := ⟨fun a b => funext fun i =>
      Matrix.ext fun u v => (hEmpty i).false u |>.elim⟩
    let H : BlockEnd d := 0
    refine ⟨complete p P.coeff H, fun k hk => (complete_sameJet p P.coeff H k hk).trans (hc k hk),
      fun j hj => complete_zero p _ _ hj, ?_⟩
    filter_upwards with t
    intro s hS
    rw [Subsingleton.elim (NormedSpace.exp (s • jet (complete p P.coeff H) (p+1) t)) 1]
    exact ⟨BlockCP.id, fun _ => rfl⟩

end AdiabaticPositivity
