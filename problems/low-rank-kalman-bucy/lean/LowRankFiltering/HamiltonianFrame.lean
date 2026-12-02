import LowRankFiltering.ContinuousFrame
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.InnerProductSpace.Positive

/-! # Linear Hamiltonian evolution for the finite-dimensional covariance equation -/

namespace LowRankFiltering

open ContinuousLinearMap MeasureTheory Set Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [CompleteSpace H]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

noncomputable def measurementGram (C : H →L[ℝ] Y) : H →L[ℝ] H :=
  C.adjoint.comp C

noncomputable def covarianceHamiltonian (A Q S : H →L[ℝ] H) : H × H →L[ℝ] H × H :=
  ((-A.adjoint).comp (fst ℝ H H) + S.comp (snd ℝ H H)).prod
    (Q.comp (fst ℝ H H) + A.comp (snd ℝ H H))

omit [FiniteDimensional ℝ H] in
theorem continuous_covarianceHamiltonian {A Q S : ℝ → H →L[ℝ] H}
    (hA : Continuous A) (hQ : Continuous Q) (hS : Continuous S) :
    Continuous (fun t => covarianceHamiltonian (A t) (Q t) (S t)) := by
  unfold covarianceHamiltonian
  have hAd : Continuous (fun t => (A t).adjoint) := adjoint.continuous.comp hA
  have hL := (hAd.neg.clm_comp (continuous_const : Continuous (fun _ : ℝ => fst ℝ H H))).add
    (hS.clm_comp (continuous_const : Continuous (fun _ : ℝ => snd ℝ H H)))
  have hR := (hQ.clm_comp (continuous_const : Continuous (fun _ : ℝ => fst ℝ H H))).add
    (hA.clm_comp (continuous_const : Continuous (fun _ : ℝ => snd ℝ H H)))
  exact (prodₗᵢ (𝕜 := ℝ) ℝ).continuous.comp (hL.prodMk hR)

structure CovarianceHamiltonianFrame (A Q S : ℝ → H →L[ℝ] H)
    (P₀ : H →L[ℝ] H) (T : ℝ) where
  U : ℝ → H →L[ℝ] H
  V : ℝ → H →L[ℝ] H
  continuousU : Continuous U
  continuousV : Continuous V
  initialU : U 0 = 1
  initialV : V 0 = P₀
  derivativeU : ∀ t ∈ Icc 0 T,
    HasDerivAt U (-(A t).adjoint * U t + S t * V t) t
  derivativeV : ∀ t ∈ Icc 0 T,
    HasDerivAt V (Q t * U t + A t * V t) t

set_option maxHeartbeats 1500000 in
-- Project the differentiable operator on the product space onto its two components.
theorem exists_covarianceHamiltonianFrame (A Q S : ℝ → H →L[ℝ] H)
    (hA : Continuous A) (hQ : Continuous Q) (hS : Continuous S)
    (P₀ : H →L[ℝ] H) {T : ℝ} (hT : 0 ≤ T) :
    Nonempty (CovarianceHamiltonianFrame A Q S P₀ T) := by
  let L (t : ℝ) := covarianceHamiltonian (A t) (Q t) (S t)
  obtain ⟨F⟩ := exists_continuousFrame L (continuous_covarianceHamiltonian hA hQ hS) hT
  let B : H →L[ℝ] H × H := (1 : H →L[ℝ] H).prod P₀
  let U (s : ℝ) := (fst ℝ H H).comp ((F.forward s).comp B)
  let V (s : ℝ) := (snd ℝ H H).comp ((F.forward s).comp B)
  have hB := F.forwardContinuous.clm_comp (continuous_const : Continuous (fun _ : ℝ => B))
  refine ⟨⟨U,V,continuous_const.clm_comp hB,continuous_const.clm_comp hB,?_,?_,?_,?_⟩⟩
  · unfold U
    rw [F.forwardZero]
    ext x
    rfl
  · unfold V
    rw [F.forwardZero]
    ext x
    rfl
  · intro t ht
    have h := (F.derivative t ht).clm_comp (hasDerivAt_const t B)
    have h' := (hasDerivAt_const t (fst ℝ H H)).clm_comp h
    apply h'.congr_deriv
    ext x
    simp [L,covarianceHamiltonian,U,V]
  · intro t ht
    have h := (F.derivative t ht).clm_comp (hasDerivAt_const t B)
    have h' := (hasDerivAt_const t (snd ℝ H H)).clm_comp h
    apply h'.congr_deriv
    ext x
    simp [L,covarianceHamiltonian,U,V]

omit [FiniteDimensional ℝ H] in
theorem covarianceHamiltonianEnergy_derivative
    {A Q : ℝ → H →L[ℝ] H} {C : ℝ → H →L[ℝ] Y} {P₀ : H →L[ℝ] H}
    {T : ℝ} (F : CovarianceHamiltonianFrame A Q (fun s => measurementGram (C s)) P₀ T)
    (z : H) {s : ℝ} (hs : s ∈ Icc 0 T) :
    HasDerivAt (fun t => ⟪F.U t z,F.V t z⟫_ℝ)
      (⟪F.U s z,Q s (F.U s z)⟫_ℝ + ‖C s (F.V s z)‖^2) s := by
  have hU := (F.derivativeU s hs).clm_apply (hasDerivAt_const s z)
  have hV := (F.derivativeV s hs).clm_apply (hasDerivAt_const s z)
  simp only [map_zero, add_zero] at hU hV
  apply (HasDerivAt.inner ℝ hU hV).congr_deriv
  let u := F.U s z
  let v := F.V s z
  change ⟪u,Q s u + A s v⟫_ℝ + ⟪-(A s).adjoint u + (C s).adjoint (C s v),v⟫_ℝ =
    ⟪u,Q s u⟫_ℝ + ‖C s v‖^2
  simp only [inner_add_left,inner_add_right,inner_neg_left,adjoint_inner_left,
    real_inner_self_eq_norm_sq]
  ring

set_option maxHeartbeats 1700000 in
-- A zero at the endpoint of the upper component forces the homogeneous path to vanish initially.
theorem covarianceHamiltonianU_isUnit
    {A Q : ℝ → H →L[ℝ] H} {C : ℝ → H →L[ℝ] Y} {P₀ : H →L[ℝ] H}
    {T : ℝ} (F : CovarianceHamiltonianFrame A Q (fun s => measurementGram (C s)) P₀ T)
    (hA : Continuous A) (hC : Continuous C)
    (hQpos : ∀ s ∈ Icc 0 T, (Q s).IsPositive) (hP₀ : P₀.IsPositive)
    {t : ℝ} (ht : t ∈ Icc 0 T) : IsUnit (F.U t) := by
  by_cases ht0 : t = 0
  · rw [ht0,F.initialU]; exact isUnit_one
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  let D (s : ℝ) := -(A s).adjoint
  have hD : Continuous D := (adjoint.continuous.comp hA).neg
  obtain ⟨G⟩ := exists_continuousFrame D hD (le_trans ht.1 ht.2)
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  suffices hinj : Function.Injective (F.U t) from
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (F.U t).toLinearMap)).mp hinj⟩
  change Function.Injective (F.U t).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  change F.U t z = 0 at hz
  let E (s : ℝ) := ⟪F.U s z,F.V s z⟫_ℝ
  have hef (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt E
      (⟪F.U s z,Q s (F.U s z)⟫_ℝ + ‖C s (F.V s z)‖^2) s :=
    covarianceHamiltonianEnergy_derivative F z ⟨hs.1,hs.2.trans ht.2⟩
  have hcE : Continuous E := by
    unfold E
    exact (F.continuousU.clm_apply continuous_const).inner
      (F.continuousV.clm_apply continuous_const)
  have hn (s : ℝ) (hs : s ∈ Icc 0 t) : 0 ≤ ⟪F.U s z,Q s (F.U s z)⟫_ℝ :=
    (hQpos s ⟨hs.1,hs.2.trans ht.2⟩).re_inner_nonneg_right _
  have hm : MonotoneOn E (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcE.continuousOn
    · intro s hs
      exact (hef s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hef s (interior_subset hs)).deriv]
      exact add_nonneg (hn s (interior_subset hs)) (sq_nonneg _)
  have hzero : 0 ≤ E 0 := by
    change 0 ≤ ⟪F.U 0 z,F.V 0 z⟫_ℝ
    rw [F.initialU,F.initialV]
    change 0 ≤ ⟪z,P₀ z⟫_ℝ
    exact hP₀.re_inner_nonneg_right _
  have hzt : E t = 0 := by simp [E,hz]
  have hE0 (s : ℝ) (hs : s ∈ Icc 0 t) : E s = 0 := by
    apply le_antisymm
    · exact (hm hs ⟨ht.1,le_rfl⟩ hs.2).trans hzt.le
    · exact hzero.trans (hm ⟨le_rfl,ht.1⟩ hs hs.1)
  have hVzero (s : ℝ) (hs : s ∈ Ioo 0 t) : C s (F.V s z) = 0 := by
    have hEeq : E =ᶠ[𝓝 s] (0 : ℝ → ℝ) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      exact hE0 r ⟨hr.1.le,hr.2.le⟩
    have hs' : s ∈ Icc 0 t := ⟨hs.1.le,hs.2.le⟩
    have hd := (hef s hs').unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hEeq)
    apply norm_eq_zero.mp
    nlinarith [hn s hs',sq_nonneg ‖C s (F.V s z)‖]
  have hVzero' (s : ℝ) (hs : s ∈ Icc 0 t) : C s (F.V s z) = 0 := by
    have hcl : IsClosed {r : ℝ | C r (F.V r z) = 0} := isClosed_eq
      (hC.clm_apply (F.continuousV.clm_apply continuous_const)) continuous_const
    have hsub := hcl.closure_subset_iff.mpr (show Ioo 0 t ⊆ {r | C r (F.V r z) = 0}
      from fun r hr => hVzero r hr)
    apply hsub
    rw [closure_Ioo htpos.ne]
    exact hs
  let L (s : ℝ) := G.backward s (F.U s z)
  have hL (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt L 0 s := by
    have h := (G.derivative' s ⟨hs.1,hs.2.trans ht.2⟩).clm_apply
      ((F.derivativeU s ⟨hs.1,hs.2.trans ht.2⟩).clm_apply (hasDerivAt_const s z))
    apply h.congr_deriv
    simp [D,measurementGram,hVzero' s hs]
  have hconst := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hL s hs).hasDerivWithinAt)
    (fun s _ => by simp : ∀ s ∈ Icc 0 t, ‖(0 : H)‖ ≤ (0 : ℝ))
    (show 0 ∈ Icc 0 t from ⟨le_rfl,ht.1⟩) ⟨ht.1,le_rfl⟩
  have hLt : L t = 0 := by simp [L,hz]
  have hG0 : G.backward 0 = 1 := by
    simpa [G.forwardZero] using G.inverse 0 ⟨le_rfl,ht.1.trans ht.2⟩
  have hL0 : L 0 = z := by simp [L,hG0,F.initialU]
  rw [hLt,hL0,zero_sub,norm_neg,zero_mul] at hconst
  exact norm_eq_zero.mp (le_antisymm hconst (norm_nonneg _))

end LowRankFiltering
