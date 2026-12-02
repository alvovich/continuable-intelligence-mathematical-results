import LowRankFiltering.LiteralGramians
import LowRankFiltering.PlantObservations

/-! # Uniform deterministic kernels in the actual trailing-window estimator -/

namespace LowRankFiltering

open Matrix Set MeasureTheory intervalIntegral
open scoped Matrix.Norms.L2Operator Topology

noncomputable def trailingRow (t s : ℝ) (i : Fin 3) : ℝ :=
  (observation * witnessTransition s t) 0 i

@[fun_prop] theorem continuous_trailingRow (t : ℝ) (i : Fin 3) :
    Continuous (fun s => trailingRow t s i) := by
  unfold trailingRow
  fun_prop

noncomputable def trailingGram (t l : ℝ) : Mat3 :=
  observationGramian (t-l) l t

theorem trailingGram_interval (t l : ℝ) :
    trailingGram t l = ∫ s in t-l..t, (observation * witnessTransition s t)ᵀ *
      (observation * witnessTransition s t) := by
  let f (s : ℝ) := (observation * witnessTransition s t)ᵀ *
    (observation * witnessTransition s t)
  change (∫ s in 0..l, f (t-l+s)) = ∫ s in t-l..t, f s
  rw [intervalIntegral.integral_comp_add_left,add_zero,show t-l+l=t by ring]

theorem continuous_trailingGram (l : ℝ) : Continuous (fun t => trailingGram t l) := by
  unfold trailingGram observationGramian
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  fun_prop

theorem trailingGram_periodic (l : ℝ) :
    Function.Periodic (fun t => trailingGram t l) (Real.pi / 2) := by
  intro t
  unfold trailingGram observationGramian
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [show t+Real.pi / 2-l+s = (t-l+s)+Real.pi / 2 by ring, witnessTransition_periodic]

theorem trailingGram_isUnit {l : ℝ} (hl : 0 < l) (t : ℝ) :
    IsUnit (trailingGram t l) := by
  obtain ⟨m,_,hm,hbound⟩ := uniform_observabilityGramian hl l
  have hform (z : Column) := (hbound (t-l) z).1
  simp only [show t-l+l=t by ring] at hform
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective ((trailingGram t l).mulVecLin)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  let z : Column := fun j _ => x j
  have he : trailingGram t l * z = 0 := by
    ext i j
    change (trailingGram t l *ᵥ x) i = 0
    exact congrFun hx i
  have hz : z = 0 := by
    have h : m * ‖z‖^2 ≤ (zᵀ * trailingGram t l * z) 0 0 := hform z
    rw [Matrix.mul_assoc,he,Matrix.mul_zero] at h
    have hn : ‖z‖ = 0 := by
      by_contra hne
      exact (not_le_of_gt (mul_pos hm (sq_pos_of_ne_zero hne))) h
    exact norm_eq_zero.mp hn
  funext j
  exact congrFun (congrFun hz j) 0

set_option maxHeartbeats 3000000 in
-- Elaborating the matrix inverse in the scoped Euclidean operator topology uses finite bases.
theorem continuous_trailingGram_inverse {l : ℝ} (hl : 0 < l) :
    Continuous (fun t => (trailingGram t l)⁻¹) := by
  have h := continuous_trailingGram l
  have hne (t : ℝ) : (trailingGram t l).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (trailingGram_isUnit hl t)).ne_zero
  have hInv : Continuous (fun t => ((trailingGram t l).det)⁻¹) := h.matrix_det.inv₀ hne
  have he (t : ℝ) : (trailingGram t l)⁻¹ =
      ((trailingGram t l).det)⁻¹ • (trailingGram t l).adjugate := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv]
  simp_rw [he]
  exact hInv.smul h.matrix_adjugate

private theorem uniform_periodic_bound (f : ℝ → ℝ) (hf : Continuous f)
    (hp : Function.Periodic f (Real.pi / 2)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |f t| ≤ M := by
  have hP : 0 < Real.pi / 2 := by positivity
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,hP.le⟩ hf.abs.continuousOn
  refine ⟨|f t|,abs_nonneg _,fun s => ?_⟩
  obtain ⟨b,hb,he⟩ := hp.exists_mem_Ico₀ hP s
  rw [he]
  exact ht ⟨hb.1,hb.2.le⟩

private theorem uniform_periodic_gap_bound (f : ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hper : ∀ d, Function.Periodic (fun t => f t d) (Real.pi / 2)) {l : ℝ}
    (hl : 0 ≤ l) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t d, d ∈ Icc 0 l → |f t d| ≤ M := by
  let S : Set (ℝ × ℝ) := Icc 0 (Real.pi / 2) ×ˢ Icc 0 l
  have hP : 0 < Real.pi / 2 := by positivity
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSn : S.Nonempty := ⟨(0,0),⟨le_rfl,hP.le⟩,⟨le_rfl,hl⟩⟩
  obtain ⟨A,_,hA⟩ := hc.exists_isMaxOn hSn hf.abs.continuousOn
  refine ⟨|f A.1 A.2|,abs_nonneg _,fun t d hd => ?_⟩
  obtain ⟨b,hb,he⟩ := (hper d).exists_mem_Ico₀ hP t
  rw [he]
  exact hA (show (b,d) ∈ S from ⟨⟨hb.1,hb.2.le⟩,hd⟩)

theorem uniform_trailingGram_inverse_entry {l : ℝ} (hl : 0 < l) (i j : Fin 3) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |(trailingGram t l)⁻¹ i j| ≤ M := by
  exact uniform_periodic_bound _ ((continuous_trailingGram_inverse hl).matrix_elem _ _)
    (fun t => by
      have h : trailingGram (t+Real.pi / 2) l = trailingGram t l := trailingGram_periodic l t
      exact congrArg (fun A : Mat3 => A⁻¹ i j) h)

theorem uniform_trailingRow {l : ℝ} (hl : 0 ≤ l) (i : Fin 3) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s t, 0 ≤ t-s → t-s ≤ l → |trailingRow t s i| ≤ M := by
  let f (s d : ℝ) := trailingRow (s+d) s i
  have hcont : Continuous (fun p : ℝ × ℝ => f p.1 p.2) := by
    unfold f trailingRow
    fun_prop
  have hper (d : ℝ) : Function.Periodic (fun s => f s d) (Real.pi / 2) := by
    intro s
    unfold f trailingRow
    dsimp only
    rw [show s+Real.pi / 2+d = s+d+Real.pi / 2 by ring,witnessTransition_periodic]
  obtain ⟨M,hM,hbound⟩ := uniform_periodic_gap_bound f hcont hper hl
  refine ⟨M,hM,fun s t h₁ h₂ => ?_⟩
  simpa only [f,show s+(t-s)=t by ring] using hbound s (t-s) ⟨h₁,h₂⟩

theorem uniform_processCoordinate {l : ℝ} (hl : 0 ≤ l) (i : Fin 3) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s t, 0 ≤ t-s → t-s ≤ l → |processCoordinate s t i| ≤ M := by
  let f (s d : ℝ) := processCoordinate s (s+d) i
  have hcont : Continuous (fun p : ℝ × ℝ => f p.1 p.2) := by
    unfold f processCoordinate
    fun_prop
  have hper (d : ℝ) : Function.Periodic (fun s => f s d) (Real.pi / 2) := by
    intro s
    unfold f processCoordinate
    dsimp only
    rw [show s+Real.pi / 2+d = s+d+Real.pi / 2 by ring,witnessTransition_periodic]
  obtain ⟨M,hM,hbound⟩ := uniform_periodic_gap_bound f hcont hper hl
  refine ⟨M,hM,fun s t h₁ h₂ => ?_⟩
  simpa only [f,show s+(t-s)=t by ring] using hbound s (t-s) ⟨h₁,h₂⟩

end LowRankFiltering
