import AdiabaticPositivity.ResetReference
import AdiabaticPositivity.Repair

/-! # Polynomial representatives for actual channel jets -/

namespace AdiabaticPositivity

open Matrix Set Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

variable {I J : Type*} {d : I → Type*} {e : J → Type*}
variable [Fintype I] [DecidableEq I] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
variable [Fintype J] [∀ j, Fintype (e j)] [∀ j, DecidableEq (e j)]

abbrev BlockMap (d : I → Type*) (e : J → Type*) [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] [∀ j, Fintype (e j)] [∀ j, DecidableEq (e j)] :=
  BlockAlg d →L[ℂ] BlockAlg e

/-- Channel positivity and preservation of the unnormalized total trace. -/
def IsCPTP (U : BlockMap d e) : Prop :=
  BlockCP U.toLinearMap ∧ ∀ X, totalTrace (U X) = totalTrace X

/-- Rectangular Choi component, as a real continuous linear map for the repair. -/
noncomputable def channelTest (i : I) (j : J) :
    BlockMap d e →L[ℝ] Matrix (d i × e j) (d i × e j) ℂ :=
  (LinearMap.toContinuousLinearMap
    (𝕜 := ℂ) (E := BlockMap d e) (F' := Matrix (d i × e j) (d i × e j) ℂ)
    { toFun := fun U => choi (component U.toLinearMap i j)
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }).restrictScalars ℝ

@[simp]
theorem channelTest_eq (i : I) (j : J) (U : BlockMap d e) :
    channelTest i j U = choi (component U.toLinearMap i j) := rfl

noncomputable def channelTraceTest (X : BlockAlg d) : BlockMap d e →L[ℝ] ℂ :=
  ((LinearMap.toContinuousLinearMap (totalTrace (d := e))).comp
    (ContinuousLinearMap.apply ℂ (BlockAlg e) X)).restrictScalars ℝ

omit [DecidableEq I] in
@[simp]
theorem channelTraceTest_eq (X : BlockAlg d) (U : BlockMap d e) :
    channelTraceTest X U = totalTrace (U X) := rfl

section
omit [DecidableEq I]
set_option maxHeartbeats 1600000 in
-- The heterogeneous matrix tests and evaluation maps use nested finite-dimensional instances.
theorem cptp_analytic_imp_polynomial {p : ℕ} {c : ℕ → BlockMap d e} :
    (∃ F : ℝ → BlockMap d e, ∃ P : FormalMultilinearSeries ℝ ℝ (BlockMap d e),
      HasFPowerSeriesAt F P 0 ∧ SameJet p P.coeff c ∧ ∀ᶠ t in 𝓝[Set.Ici 0] 0, IsCPTP (F t)) →
    (∃ x : ℕ → BlockMap d e, SameJet p x c ∧ (∀ k, p + 1 < k → x k = 0) ∧
      ∀ᶠ t in 𝓝[Set.Ici 0] 0, IsCPTP (jet x (p + 1) t)) := by
  classical
  rintro ⟨F, P, hF, hP, hC⟩
  have ht (X : BlockAlg d) : channelTraceTest (e := e) X (P.coeff 0) = totalTrace X ∧
      ∀ j, 0 < j → channelTraceTest (e := e) X (P.coeff j) = 0 := by
    exact analytic_affine_coeff hF (channelTraceTest X) (totalTrace X)
      (hC.mono fun t ht => ht.2 X)
  by_cases he : 0 < totalDim e
  · obtain ⟨D, -, hDtr, r, hr, hD⟩ := strict_channel_reference (d := d) (e := e) he
    let C := LinearMap.toContinuousLinearMap D
    let T (i : I × J) := channelTest (d := d) (e := e) i.1 i.2
    obtain ⟨a, -, ha⟩ := eventually_repaired_all hF p C T
      (fun i => hC.mono fun t ht => ((blockCP_iff_choi _).1 ht.1 i.1 i.2).nonneg)
      (fun i => ⟨r, hr, hD i.1 i.2⟩)
    let extra := a • (C - P.coeff 0)
    refine ⟨complete p P.coeff extra,
      (fun k hk => (complete_sameJet p P.coeff extra k hk).trans (hP k hk)), ?_, ?_⟩
    · intro k hk
      exact complete_zero p _ _ hk
    · filter_upwards [ha] with t hpos
      rw [← repair_eq_complete_jet P.coeff p C a t]
      refine ⟨(blockCP_iff_choi _).2 (fun i j => hpos (i,j)), ?_⟩
      intro X
      let T := (channelTraceTest (e := e) X).toLinearMap
      change T (repaired P.coeff p C a t) = totalTrace X
      exact repaired_affine P.coeff T (totalTrace X) C a t (ht X).1 (ht X).2 (hDtr X) p
  · have hn : totalDim e = 0 := Nat.eq_zero_of_not_pos he
    have hEmpty (j : J) : IsEmpty (e j) := by
      apply Fintype.card_eq_zero_iff.mp
      apply Nat.eq_zero_of_le_zero
      calc
        _ ≤ totalDim e := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
        _ = 0 := hn
    let x := complete p P.coeff (0 : BlockMap d e)
    refine ⟨x, ?_, ?_, ?_⟩
    · intro k hk
      exact (complete_sameJet p P.coeff (0 : BlockMap d e) k hk).trans (hP k hk)
    · intro k hk
      exact complete_zero p _ _ hk
    · filter_upwards with t
      refine ⟨?_, ?_⟩
      · intro s Z hZ j
        have : IsEmpty (Fin s × e j) := ⟨fun p => (hEmpty j).false p.2⟩
        have hm : blockAmplify (jet x (p + 1) t).toLinearMap Z j = 0 :=
          Subsingleton.elim _ _
        rw [hm]
        exact Matrix.PosSemidef.zero
      · intro X
        have hz : jet x (p+1) t = jet P.coeff p t := by
          simpa [x, repaired] using (repair_eq_complete_jet P.coeff p (0 : BlockMap d e) 0 t).symm
        rw [hz]
        let T := (channelTraceTest (e := e) X).toLinearMap
        change T (jet P.coeff p t) = totalTrace X
        exact jet_constant_image P.coeff T (totalTrace X) (ht X).1 (ht X).2 p t

theorem cptp_analytic_iff_polynomial (p : ℕ) (c : ℕ → BlockMap d e) :
    (∃ F : ℝ → BlockMap d e, ∃ P : FormalMultilinearSeries ℝ ℝ (BlockMap d e),
      HasFPowerSeriesAt F P 0 ∧ SameJet p P.coeff c ∧ ∀ᶠ t in 𝓝[Set.Ici 0] 0, IsCPTP (F t)) ↔
    (∃ x : ℕ → BlockMap d e, SameJet p x c ∧ (∀ k, p + 1 < k → x k = 0) ∧
      ∀ᶠ t in 𝓝[Set.Ici 0] 0, IsCPTP (jet x (p + 1) t)) := by
  constructor
  · exact cptp_analytic_imp_polynomial
  · rintro ⟨x, hx, hz, hC⟩
    refine ⟨_, _, (jet_hasFiniteSeries x (p + 1) hz).hasFPowerSeriesAt, ?_, hC⟩
    intro k hk
    simpa [FormalMultilinearSeries.coeff] using hx k hk

end

end AdiabaticPositivity
