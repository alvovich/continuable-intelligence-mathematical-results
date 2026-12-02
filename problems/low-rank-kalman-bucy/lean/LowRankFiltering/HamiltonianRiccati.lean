import LowRankFiltering.HamiltonianFrame
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Existence of the positive finite-horizon solution of the exact Riccati equation -/

namespace LowRankFiltering

open ContinuousLinearMap MeasureTheory Set Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [CompleteSpace H]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private theorem eq_initial_of_zero_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} {f : ℝ → E} (ht : t ∈ Icc 0 T)
    (hD : ∀ s ∈ Icc 0 T, HasDerivAt f 0 s) : f t = f 0 := by
  have h := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hD s hs).hasDerivWithinAt)
    (fun s _ => by simp : ∀ s ∈ Icc 0 T, ‖(0 : E)‖ ≤ (0 : ℝ))
    (show 0 ∈ Icc 0 T from ⟨le_rfl,ht.1.trans ht.2⟩) ht
  rw [zero_mul] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

omit [FiniteDimensional ℝ H] in
theorem measurementGram_selfAdjoint (C : H →L[ℝ] Y) :
    IsSelfAdjoint (measurementGram C) := by
  exact (isPositive_adjoint_comp_self C).isSelfAdjoint

omit [FiniteDimensional ℝ H] in
private theorem hamiltonian_symmetry
    {A Q S : ℝ → H →L[ℝ] H} {P₀ : H →L[ℝ] H} {T : ℝ}
    (F : CovarianceHamiltonianFrame A Q S P₀ T)
    (hQ : ∀ s ∈ Icc 0 T, IsSelfAdjoint (Q s))
    (hS : ∀ s ∈ Icc 0 T, IsSelfAdjoint (S s)) (h₀ : IsSelfAdjoint P₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    star (F.U t) * F.V t = star (F.V t) * F.U t := by
  let W (r : ℝ) := star (F.U r) * F.V r - star (F.V r) * F.U r
  have hW (r : ℝ) (hr : r ∈ Icc 0 T) : HasDerivAt W 0 r := by
    have hU := F.derivativeU r hr
    have hV := F.derivativeV r hr
    have h := (hU.star.mul hV).sub (hV.star.mul hU)
    apply h.congr_deriv
    simp only [← star_eq_adjoint,star_add,star_mul,star_neg,star_star,
      (hQ r hr).star_eq,(hS r hr).star_eq]
    noncomm_ring
  have h := eq_initial_of_zero_derivative ht hW
  change star (F.U t) * F.V t - star (F.V t) * F.U t = _ at h
  have h₀' : W 0 = 0 := by
    simp [W,F.initialU,F.initialV,h₀.star_eq]
  exact sub_eq_zero.mp (h.trans h₀')

/-- The Riccati solution is the lower Hamiltonian component times the actual upper inverse. -/
noncomputable def covarianceRiccati
    {A Q S : ℝ → H →L[ℝ] H} {P₀ : H →L[ℝ] H} {T : ℝ}
    (F : CovarianceHamiltonianFrame A Q S P₀ T) (t : ℝ) : H →L[ℝ] H :=
  F.V t * Ring.inverse (F.U t)

private theorem actual_inverse_derivative {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [HasSummableGeomSeries E] {u : ℝ → E} {D : E} {t : ℝ} (hu : IsUnit (u t))
    (hD : HasDerivAt u D t) :
    HasDerivAt (fun s => Ring.inverse (u s))
      (-(Ring.inverse (u t) * D * Ring.inverse (u t))) t := by
  obtain ⟨v,hv⟩ := hu
  have h := hasFDerivAt_ringInverse (𝕜 := ℝ) v
  rw [hv] at h
  apply (h.comp_hasDerivAt t hD).congr_deriv
  have he : Ring.inverse (u t) = ↑v⁻¹ := by rw [← hv,Ring.inverse_unit]
  rw [he]
  rfl

omit [FiniteDimensional ℝ H] in
-- Use the actual inverse derivative on the finite-dimensional Banach algebra.
theorem covarianceRiccati_derivative
    {A Q S : ℝ → H →L[ℝ] H} {P₀ : H →L[ℝ] H} {T : ℝ}
    (F : CovarianceHamiltonianFrame A Q S P₀ T) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hu : IsUnit (F.U t)) :
    HasDerivAt (covarianceRiccati F)
      (A t * covarianceRiccati F t + covarianceRiccati F t * (A t).adjoint +
        Q t - covarianceRiccati F t * S t * covarianceRiccati F t) t := by
  let L := Ring.inverse (F.U t)
  have hL : F.U t * L = 1 := Ring.mul_inverse_cancel _ hu
  have huD := actual_inverse_derivative hu (F.derivativeU t ht)
  apply ((F.derivativeV t ht).mul huD).congr_deriv
  change (Q t * F.U t + A t * F.V t) * L +
    F.V t * -(L * (-(A t).adjoint * F.U t + S t * F.V t) * L) =
    A t * (F.V t * L) + F.V t * L * (A t).adjoint + Q t -
      F.V t * L * S t * (F.V t * L)
  calc
    _ = Q t * (F.U t * L) + A t * (F.V t * L) +
        F.V t * L * (A t).adjoint * (F.U t * L) -
        F.V t * L * S t * (F.V t * L) := by noncomm_ring
    _ = _ := by rw [hL,mul_one,mul_one]; abel

omit [FiniteDimensional ℝ H] in
private theorem covarianceRiccati_selfAdjoint
    {A Q S : ℝ → H →L[ℝ] H} {P₀ : H →L[ℝ] H} {T : ℝ}
    (F : CovarianceHamiltonianFrame A Q S P₀ T)
    (hQ : ∀ s ∈ Icc 0 T, IsSelfAdjoint (Q s))
    (hS : ∀ s ∈ Icc 0 T, IsSelfAdjoint (S s)) (h₀ : IsSelfAdjoint P₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hu : IsUnit (F.U t)) :
    IsSelfAdjoint (covarianceRiccati F t) := by
  let L := Ring.inverse (F.U t)
  have hl : F.U t * L = 1 := Ring.mul_inverse_cancel _ hu
  have hls : star L * star (F.U t) = 1 := by
    rw [← star_mul,hl,star_one]
  change star (F.V t * L) = F.V t * L
  rw [star_mul]
  calc
    _ = star L * (star (F.V t) * F.U t) * L := by
      rw [mul_assoc, mul_assoc _ (F.U t), hl, mul_one]
    _ = star L * (star (F.U t) * F.V t) * L := by rw [hamiltonian_symmetry F hQ hS h₀ ht]
    _ = _ := by rw [← mul_assoc, hls,one_mul]

omit [FiniteDimensional ℝ H] in
-- The nonnegative energy derivative controls all covariances along the Hamiltonian path.
theorem covarianceRiccati_positive
    {A Q : ℝ → H →L[ℝ] H} {C : ℝ → H →L[ℝ] Y} {P₀ : H →L[ℝ] H} {T : ℝ}
    (F : CovarianceHamiltonianFrame A Q (fun s => measurementGram (C s)) P₀ T)
    (hQ : ∀ s ∈ Icc 0 T, (Q s).IsPositive) (h₀ : P₀.IsPositive)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hu : IsUnit (F.U t)) :
    (covarianceRiccati F t).IsPositive := by
  apply (isPositive_iff' _).mpr
  refine ⟨covarianceRiccati_selfAdjoint F (fun s hs => (hQ s hs).isSelfAdjoint)
    (fun s _ => measurementGram_selfAdjoint (C s)) h₀.isSelfAdjoint ht hu,?_⟩
  intro x
  let z := Ring.inverse (F.U t) x
  have hu' : F.U t z = x := by
    have h := congrArg (fun M : H →L[ℝ] H => M x) (Ring.mul_inverse_cancel _ hu)
    exact h
  let e (s : ℝ) := ⟪F.U s z,F.V s z⟫_ℝ
  have hD (s : ℝ) (hs : s ∈ Icc 0 T) := covarianceHamiltonianEnergy_derivative F z hs
  have hc : Continuous e := (F.continuousU.clm_apply continuous_const).inner
    (F.continuousV.clm_apply continuous_const)
  have hm : MonotoneOn e (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hc.continuousOn
    · intro s hs
      exact (hD s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hD s (interior_subset hs)).deriv]
      exact add_nonneg ((hQ s (interior_subset hs)).re_inner_nonneg_right _) (sq_nonneg _)
  have hz : 0 ≤ e 0 := by
    change 0 ≤ ⟪F.U 0 z,F.V 0 z⟫_ℝ
    rw [F.initialU,F.initialV]
    exact h₀.re_inner_nonneg_right _
  have h := hz.trans (hm ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1)
  rw [show e t = ⟪x,covarianceRiccati F t x⟫_ℝ from by
    change ⟪F.U t z,F.V t z⟫_ℝ = _
    rw [hu']
    rfl] at h
  rwa [real_inner_comm]

theorem exists_positiveCovarianceRiccati (A Q : ℝ → H →L[ℝ] H) (C : ℝ → H →L[ℝ] Y)
    (hA : Continuous A) (hQ : Continuous Q) (hC : Continuous C)
    (P₀ : H →L[ℝ] H) (h₀ : P₀.IsPositive) {T : ℝ} (hT : 0 ≤ T)
    (hpos : ∀ s ∈ Icc 0 T, (Q s).IsPositive) :
    ∃ P : ℝ → H →L[ℝ] H, P 0 = P₀ ∧
      ∀ t ∈ Icc 0 T, (P t).IsPositive ∧
        HasDerivAt P (A t * P t + P t * (A t).adjoint + Q t -
          P t * measurementGram (C t) * P t) t := by
  have hS : Continuous (fun s => measurementGram (C s)) :=
    (adjoint.continuous.comp hC).clm_comp hC
  obtain ⟨F⟩ := exists_covarianceHamiltonianFrame A Q _ hA hQ hS P₀ hT
  refine ⟨covarianceRiccati F,by simp [covarianceRiccati,F.initialU,F.initialV],?_⟩
  intro t ht
  have hu := covarianceHamiltonianU_isUnit F hA hC hpos h₀ ht
  exact ⟨covarianceRiccati_positive F hpos h₀ ht hu, covarianceRiccati_derivative F ht hu⟩

end LowRankFiltering
