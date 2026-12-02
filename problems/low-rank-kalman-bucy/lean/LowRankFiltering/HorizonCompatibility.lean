import LowRankFiltering.GaussianSourceSpan
import LowRankFiltering.NoiseProjection
import LowRankFiltering.ActualOptimalTrajectory

/-! # The actual Wiener integral does not depend on the enclosing finite horizon -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter intervalIntegral ContinuousLinearMap
open scoped ProbabilityTheory ENNReal NNReal Topology InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)

theorem wiener_window_clock_pairing {T b : ℝ} (hT : 0 ≤ T) (hb : b ∈ Icc 0 T)
    (f : ℝ → ℝ) (hf : Continuous f) (a : Horizon T) :
    ⟪wienerIntegral hB hT (windowKernel hT f hf 0 b),brownianLp hB (brownianTime a)⟫_ℝ =
      ∫ r in 0..min b a.val, f r := by
  rw [← wienerIntegral_pulse hB hT a,(wienerIntegral hB hT).inner_map_map]
  rw [← windowKernel_const_clock hT a]
  rcases le_total b a.val with h|h
  · rw [min_eq_left h,real_inner_comm]
    rw [windowKernel_nested_pairing hT hb.1 h a.property.2]
    simp only [one_mul]
  · rw [min_eq_right h,windowKernel_nested_pairing hT a.property.1 h hb.2]
    simp only [mul_one]

theorem wienerIntegral_past_orthogonal_increment {T : ℝ} (hT : 0 ≤ T)
    (a : ℝ≥0) (ha : T ≤ a) (f : Lp ℝ 2 (timeMeasure T)) :
    ⟪wienerIntegral hB hT f,brownianLp hB a - brownianLp hB ⟨T,hT⟩⟫_ℝ = 0 := by
  rw [real_inner_comm]
  apply wienerIntegral_orthogonal_of_pulses hB hT
  intro s
  rw [inner_sub_left,brownianLp_inner hB a (brownianTime s),
    brownianLp_inner hB (⟨T,hT⟩ : ℝ≥0) (brownianTime s)]
  have h₁ : brownianTime s ≤ a := s.property.2.trans ha
  have h₂ : brownianTime s ≤ (⟨T,hT⟩ : ℝ≥0) := s.property.2
  rw [min_eq_right h₁,min_eq_right h₂,sub_self]

set_option maxHeartbeats 2100000 in
-- Match every actual Brownian clock pairing, then use closure of the common clock span.
/-- A deterministic cutoff integral is independent of the finite horizon used to define it. -/
theorem wiener_window_horizon_invariant {S T b : ℝ}
    (hS : 0 ≤ S) (hST : S ≤ T) (hb : b ∈ Icc 0 S)
    (f : ℝ → ℝ) (hf : Continuous f) :
    wienerIntegral hB hS (windowKernel hS f hf 0 b) =
      wienerIntegral hB (hS.trans hST) (windowKernel (hS.trans hST) f hf 0 b) := by
  have hT : 0 ≤ T := hS.trans hST
  let y (r : Horizon T) := brownianLp hB (brownianTime r)
  let U := Submodule.span ℝ (range y)
  let L := wienerIntegral hB hS (windowKernel hS f hf 0 b)
  let R := wienerIntegral hB hT (windowKernel hT f hf 0 b)
  have hclosed : IsClosed (U.topologicalClosure : Set (Lp ℝ 2 P)) :=
    Submodule.isClosed_topologicalClosure _
  have hLift (r : Horizon S) : brownianLp hB (brownianTime r) ∈ U.topologicalClosure := by
    let rT : Horizon T := ⟨r.val,r.property.1,r.property.2.trans hST⟩
    exact U.le_topologicalClosure (Submodule.subset_span (mem_range_self rT))
  have hL : L ∈ U.topologicalClosure :=
    wienerIntegral_mem_closedSubmodule U.topologicalClosure hclosed hB hS hLift _
  have hR : R ∈ U.topologicalClosure := wienerIntegral_mem_closedSubmodule
    U.topologicalClosure hclosed hB hT
    (fun r => U.le_topologicalClosure (Submodule.subset_span (mem_range_self r))) _
  have horth : L-R ∈ Uᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a,rfl⟩
      rw [real_inner_comm (L-R),inner_sub_left]
      have hTa : ⟪R,y a⟫_ℝ = ∫ r in 0..min b a.val, f r :=
        wiener_window_clock_pairing hB hT ⟨hb.1,hb.2.trans hST⟩ f hf a
      rw [hTa]
      by_cases ha : a.val ≤ S
      · let aS : Horizon S := ⟨a.val,a.property.1,ha⟩
        exact sub_eq_zero.mpr
          (show ⟪L,y a⟫_ℝ = ∫ r in 0..min b a.val, f r from
            wiener_window_clock_pairing hB hS hb f hf aS)
      · have haS : S ≤ a.val := le_of_not_ge ha
        let uS : Horizon S := ⟨S,hS,le_rfl⟩
        have he : ⟪L,y a⟫_ℝ = ⟪L,brownianLp hB (brownianTime uS)⟫_ℝ := by
          have hi := wienerIntegral_past_orthogonal_increment hB hS (brownianTime a) haS
            (windowKernel hS f hf 0 b)
          rw [inner_sub_right] at hi
          exact sub_eq_zero.mp hi
        rw [he,wiener_window_clock_pairing hB hS hb f hf uS]
        change (∫ r in 0..min b S, f r) - (∫ r in 0..min b a.val, f r) = 0
        rw [min_eq_left hb.2,min_eq_left (hb.2.trans haS),sub_self]
    · simp
    · intro x z _ _ hx hz
      rw [inner_add_left,hx,hz,add_zero]
    · intro a x _ h
      rw [real_inner_smul_left,h,mul_zero]
  have hcl : L-R ∈ Uᗮᗮ := by
    rw [Submodule.orthogonal_orthogonal_eq_closure]
    exact Submodule.sub_mem _ hL hR
  have he := (Submodule.mem_orthogonal _ _).mp hcl _ horth
  exact sub_eq_zero.mp (inner_self_eq_zero.mp he)

section Model

variable {H D Y J K : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [Fintype J] [Fintype K]
variable {W : J → ℝ≥0 → Ω → ℝ} {N : K → ℝ≥0 → Ω → ℝ}
variable {A : ℝ → H →L[ℝ] H} {S T : ℝ}

theorem linearGaussianState_horizon_invariant (E : ContinuousFrame A T)
    (X : H →L[ℝ] Lp ℝ 2 P) {G : ℝ → D →L[ℝ] H} (hG : Continuous G)
    (b : J → D) (hW : ∀ j, IsPreBrownianReal (W j) P)
    (hS : 0 ≤ S) (hST : S ≤ T) {t : ℝ} (ht : t ∈ Icc 0 S) (u : H) :
    linearGaussianState (E.restrict hST) X hG b hW hS t u =
      linearGaussianState E X hG b hW (hS.trans hST) t u := by
  unfold linearGaussianState
  congr 1
  unfold noiseIntegralSum
  apply Finset.sum_congr rfl
  intro j _
  exact wiener_window_horizon_invariant (hW j) hS hST ht
    (sourceWaveform E G b t u j) (continuous_sourceWaveform E hG b t u j)

omit [Fintype K] in
theorem linearObservation_horizon_invariant (E : ContinuousFrame A T)
    (X : H →L[ℝ] Lp ℝ 2 P) {G : ℝ → D →L[ℝ] H} (hG : Continuous G)
    (b : J → D) (hW : ∀ j, IsPreBrownianReal (W j) P)
    (C : ℝ → H →L[ℝ] Y) (c : K → Y) (hN : ∀ k, IsPreBrownianReal (N k) P)
    (hS : 0 ≤ S) (hST : S ≤ T) (k : K) (t : Horizon S) :
    linearObservation (E.restrict hST) X hG b hW hS C c hN (k,t) =
      linearObservation E X hG b hW (hS.trans hST) C c hN
        (k,⟨t.val,t.property.1,t.property.2.trans hST⟩) := by
  unfold linearObservation
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le t.property.1] at hr
  exact linearGaussianState_horizon_invariant E X hG b hW hS hST
    ⟨hr.1,hr.2.trans t.property.2⟩ _

omit [CompleteSpace Y] in
theorem linearGaussianError_horizon_invariant (E : ContinuousFrame A T)
    (X : H →L[ℝ] Lp ℝ 2 P) {G : ℝ → D →L[ℝ] H} (hG : Continuous G)
    {L : ℝ → Y →L[ℝ] H} (hL : Continuous L) (b : J → D) (c : K → Y)
    (hW : ∀ j, IsPreBrownianReal (W j) P) (hN : ∀ k, IsPreBrownianReal (N k) P)
    (hS : 0 ≤ S) (hST : S ≤ T) {t : ℝ} (ht : t ∈ Icc 0 S) (u : H) :
    linearGaussianError (E.restrict hST) X hG hL b c hW hN hS t u =
      linearGaussianError E X hG hL b c hW hN (hS.trans hST) t u := by
  unfold linearGaussianError
  rw [linearGaussianState_horizon_invariant E X hG b hW hS hST ht u]
  congr 1
  unfold noiseIntegralSum
  apply Finset.sum_congr rfl
  intro k _
  exact wiener_window_horizon_invariant (hN k) hS hST ht
    (sourceWaveform E L c t u k) (continuous_sourceWaveform E hL c t u k)

end Model

end LowRankFiltering
