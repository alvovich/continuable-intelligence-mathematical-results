import LowRankFiltering.IndependentGaussianProcess
import LowRankFiltering.GeneralGaussianState

/-! # The actual initial Gaussian state and all independent Wiener source coordinates -/

namespace LowRankFiltering

open ProbabilityTheory MeasureTheory Set Filter ContinuousLinearMap
open scoped ProbabilityTheory ENNReal NNReal Topology InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {H J K : Type} {T : ℝ}
variable {W : J → ℝ≥0 → Ω → ℝ} {N : K → ℝ≥0 → Ω → ℝ}

abbrev GaussianSourceIndex (H J K : Type) (T : ℝ) (i : Unit ⊕ (J ⊕ K)) : Type :=
  Sum.elim (fun _ : Unit => H) (fun _ : J ⊕ K => Horizon T) i

def rawGaussianSources (X : H → Ω → ℝ) (W : J → ℝ≥0 → Ω → ℝ) (N : K → ℝ≥0 → Ω → ℝ) :
    ∀ i : Unit ⊕ (J ⊕ K), GaussianSourceIndex H J K T i → Ω → ℝ
  | .inl _ => X
  | .inr (.inl j) => fun s => W j (brownianTime s)
  | .inr (.inr k) => fun s => N k (brownianTime s)

noncomputable def gaussianLpSources (X : H → Lp ℝ 2 P)
    (hW : ∀ j, IsPreBrownianReal (W j) P) (hN : ∀ k, IsPreBrownianReal (N k) P) :
    (Σ i : Unit ⊕ (J ⊕ K), GaussianSourceIndex H J K T i) → Lp ℝ 2 P
  | ⟨.inl _,u⟩ => X u
  | ⟨.inr (.inl j),s⟩ => brownianLp (hW j) (brownianTime s)
  | ⟨.inr (.inr k),s⟩ => brownianLp (hN k) (brownianTime s)

theorem gaussianLpSources_joint [Finite J] [Finite K]
    (X : H → Lp ℝ 2 P) (Xraw : H → Ω → ℝ) (hX : IsGaussianProcess Xraw P)
    (hEq : ∀ u, Xraw u =ᵐ[P] (X u : Ω → ℝ))
    (hW : ∀ j, IsPreBrownianReal (W j) P) (hN : ∀ k, IsPreBrownianReal (N k) P)
    (hI : iIndepFun (fun i ω s => rawGaussianSources (T := T) Xraw W N i s ω) P) :
    IsGaussianProcess (fun p => (gaussianLpSources (T := T) X hW hN p : Ω → ℝ)) P := by
  let F := rawGaussianSources (T := T) Xraw W N
  have h (i : Unit ⊕ (J ⊕ K)) : IsGaussianProcess (F i) P := by
    rcases i with u|j|k
    · exact hX
    · exact (hW j).isGaussianProcess.comp_right brownianTime
    · exact (hN k).isGaussianProcess.comp_right brownianTime
  apply (independent_gaussian_processes_joint F h hI).congr
  rintro ⟨i,s⟩
  rcases i with u|j|k
  · exact hEq s
  · exact (MemLp.coeFn_toLp ((hW j).isGaussianProcess.hasGaussianLaw_eval
      (brownianTime s)).memLp_two).symm
  · exact (MemLp.coeFn_toLp ((hN k).isGaussianProcess.hasGaussianLaw_eval
      (brownianTime s)).memLp_two).symm

theorem gaussianLpSources_centered [IsProbabilityMeasure P]
    (X : H → Lp ℝ 2 P) (hX : ∀ u, ∫ ω, X u ω ∂P = 0)
    (hW : ∀ j, IsPreBrownianReal (W j) P) (hN : ∀ k, IsPreBrownianReal (N k) P)
    (hT : 0 ≤ T) (p : Σ i : Unit ⊕ (J ⊕ K), GaussianSourceIndex H J K T i) :
    ∫ ω, gaussianLpSources X hW hN p ω ∂P = 0 := by
  obtain ⟨i,s⟩ := p
  rcases i with u|j|k
  · exact hX s
  · change ∫ ω, brownianLp (hW j) (brownianTime s) ω ∂P = 0
    rw [← wienerIntegral_pulse (hW j) hT s]
    exact wienerIntegral_centered (hW j) hT _
  · change ∫ ω, brownianLp (hN k) (brownianTime s) ω ∂P = 0
    rw [← wienerIntegral_pulse (hN k) hT s]
    exact wienerIntegral_centered (hN k) hT _

theorem rawGaussianSources_indep_coords
    (Xraw : H → Ω → ℝ)
    (hI : iIndepFun (fun i ω s => rawGaussianSources (T := T) Xraw W N i s ω) P)
    {i j : Unit ⊕ (J ⊕ K)} (hij : i ≠ j)
    (s : GaussianSourceIndex H J K T i) (t : GaussianSourceIndex H J K T j) :
    rawGaussianSources Xraw W N i s ⟂ᵢ[P] rawGaussianSources Xraw W N j t :=
  (hI.indepFun hij).comp (measurable_pi_apply s) (measurable_pi_apply t)

theorem initial_inner_brownian_of_indep [IsProbabilityMeasure P]
    (X : Lp ℝ 2 P)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hT : 0 ≤ T)
    (hI : ∀ s : Horizon T, (X : Ω → ℝ) ⟂ᵢ[P] B (brownianTime s)) (s : Horizon T) :
    ⟪X,brownianLp hB (brownianTime s)⟫_ℝ = 0 := by
  rw [← wienerIntegral_pulse hB hT s]
  have h := wienerIntegral_orthogonal_of_independent hB hT (Lp.memLp X) hI (clockPulse s)
  rw [Lp.toLp_coeFn] at h
  exact h

end LowRankFiltering
