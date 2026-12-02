import LowRankFiltering.HamiltonianRiccati

/-! # The mixed state/error covariance has the original two-drift evolution -/

namespace LowRankFiltering

open ContinuousLinearMap MeasureTheory Set Filter intervalIntegral
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {A F : ℝ → H →L[ℝ] H} {T : ℝ}

/-- Convolution of a common noise through the two actual normalized frames. -/
noncomputable def mixedCovariance (E : ContinuousFrame F T) (P : ContinuousFrame A T)
    (Q : ℝ → H →L[ℝ] H) (V₀ : H →L[ℝ] H) (t : ℝ) : H →L[ℝ] H :=
  E.forward t * (V₀ + ∫ s in 0..t, E.backward s * Q s * star (P.backward s)) *
    star (P.forward t)

theorem mixedCovariance_zero (E : ContinuousFrame F T) (P : ContinuousFrame A T)
    (Q : ℝ → H →L[ℝ] H) (V₀ : H →L[ℝ] H) :
    mixedCovariance E P Q V₀ 0 = V₀ := by
  simp [mixedCovariance,E.forwardZero,P.forwardZero]

set_option maxHeartbeats 900000 in
-- Transport the common noise through both actual invertible continuous frames.
theorem mixedCovariance_derivative (E : ContinuousFrame F T) (P : ContinuousFrame A T)
    {Q : ℝ → H →L[ℝ] H} (hQ : Continuous Q) (V₀ : H →L[ℝ] H) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    HasDerivAt (mixedCovariance E P Q V₀)
      (F t * mixedCovariance E P Q V₀ t + mixedCovariance E P Q V₀ t * star (A t) + Q t) t := by
  let G (s : ℝ) := E.backward s * Q s * star (P.backward s)
  have hG : Continuous G := (E.backwardContinuous.mul hQ).mul (P.backwardContinuous.star)
  have hInt := intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 t)
    hG.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  let J (s : ℝ) := V₀ + ∫ r in 0..s, G r
  have hJ : HasDerivAt J (G t) t := hInt.const_add V₀
  have h := ((E.derivative t ht).mul hJ).mul (P.derivative t ht).star
  apply h.congr_deriv
  change (F t * E.forward t * J t + E.forward t * G t) * star (P.forward t) +
      E.forward t * J t * star (A t * P.forward t) =
    F t * (E.forward t * J t * star (P.forward t)) +
      (E.forward t * J t * star (P.forward t)) * star (A t) + Q t
  have hInvP : star (P.backward t) * star (P.forward t) = 1 := by
    rw [← star_mul,P.inverse t ht,star_one]
  have hNoise : E.forward t * G t * star (P.forward t) = Q t := by
    calc
      _ = (E.forward t * E.backward t) * Q t *
        (star (P.backward t) * star (P.forward t)) := by unfold G; noncomm_ring
      _ = _ := by rw [E.inverse t ht,hInvP,one_mul,mul_one]
  rw [add_mul,hNoise,star_mul]
  noncomm_ring

theorem mixedCovariance_Duhamel (E : ContinuousFrame F T) (P : ContinuousFrame A T)
    {Q : ℝ → H →L[ℝ] H} (hQ : Continuous Q) (V₀ : H →L[ℝ] H) (t : ℝ) :
    mixedCovariance E P Q V₀ t =
      E.forward t * V₀ * star (P.forward t) +
      (∫ s in 0..t, (E.forward t * E.backward s) * Q s *
        star (P.forward t * P.backward s)) := by
  let L := (ContinuousLinearMap.mul ℝ (H →L[ℝ] H) (E.forward t))
  let R := (ContinuousLinearMap.mul ℝ (H →L[ℝ] H)).flip (star (P.forward t))
  let C := R.comp L
  let G (s : ℝ) := E.backward s * Q s * star (P.backward s)
  have hG : Continuous G := (E.backwardContinuous.mul hQ).mul P.backwardContinuous.star
  have hI := C.intervalIntegral_comp_comm (hG.intervalIntegrable (μ := volume) 0 t)
  have he : (fun s => (E.forward t * E.backward s) * Q s *
      star (P.forward t * P.backward s)) = fun s => C (G s) := by
    funext s
    change _ = E.forward t * (E.backward s * Q s * star (P.backward s)) * star (P.forward t)
    rw [star_mul]
    noncomm_ring
  rw [he,hI]
  change E.forward t * (V₀ + ∫ r in 0..t, G r) * star (P.forward t) =
    E.forward t * V₀ * star (P.forward t) +
      E.forward t * (∫ r in 0..t, G r) * star (P.forward t)
  simp only [mul_add,add_mul]

set_option maxHeartbeats 1200000 in
-- Conjugating by the two actual inverses gives zero derivative for the solution difference.
theorem mixedCovariance_solution_unique (E : ContinuousFrame F T) (P : ContinuousFrame A T)
    {Q R S : ℝ → H →L[ℝ] H} (h₀ : R 0 = S 0)
    (hR : ∀ t ∈ Icc 0 T, HasDerivAt R (F t * R t + R t * star (A t) + Q t) t)
    (hS : ∀ t ∈ Icc 0 T, HasDerivAt S (F t * S t + S t * star (A t) + Q t) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : R t = S t := by
  let J (s : ℝ) := E.backward s * (R s-S s) * star (P.backward s)
  have hD (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt J 0 s := by
    apply (((E.derivative' s hs).mul ((hR s hs).sub (hS s hs))).mul
      (P.derivative' s hs).star).congr_deriv
    change (-(E.backward s * F s) * (R s-S s) + E.backward s *
      ((F s * R s + R s * star (A s) + Q s) -
        (F s * S s + S s * star (A s) + Q s))) * star (P.backward s) +
      E.backward s * (R s-S s) * star (-(P.backward s * A s)) = 0
    simp only [star_neg,star_mul]
    noncomm_ring
  have hnorm := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hD s hs).hasDerivWithinAt)
    (fun s _ => by simp : ∀ s ∈ Icc 0 T, ‖(0 : H →L[ℝ] H)‖ ≤ (0 : ℝ))
    (show 0 ∈ Icc 0 T from ⟨le_rfl,ht.1.trans ht.2⟩) ht
  have hzero : J 0 = 0 := by simp [J,h₀]
  rw [hzero,sub_zero,zero_mul] at hnorm
  have hz := norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
  have hstar : star (P.backward t) * star (P.forward t) = 1 := by
    rw [← star_mul,P.inverse t ht,star_one]
  have hS' : R t-S t = E.forward t * J t * star (P.forward t) := by
    unfold J
    calc
      _ = (E.forward t * E.backward t) * (R t-S t) *
        (star (P.backward t) * star (P.forward t)) := by rw [E.inverse t ht,hstar,one_mul,mul_one]
      _ = _ := by noncomm_ring
  rw [hz,mul_zero,zero_mul] at hS'
  exact sub_eq_zero.mp hS'

theorem mixedCovariance_is_Riccati (E : ContinuousFrame F T) (P : ContinuousFrame A T)
    (C : ℝ → H →L[ℝ] Y) (R : ℝ → H →L[ℝ] H) (V₀ : H →L[ℝ] H)
    {Q : ℝ → H →L[ℝ] H} (hQ : Continuous Q) (h₀ : R 0 = V₀)
    (hF : ∀ t ∈ Icc 0 T, F t = A t - R t * measurementGram (C t))
    (hR : ∀ t ∈ Icc 0 T, HasDerivAt R (A t * R t + R t * (A t).adjoint + Q t -
      R t * measurementGram (C t) * R t) t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    mixedCovariance E P Q V₀ t = R t := by
  refine mixedCovariance_solution_unique E P (Q := Q)
    ((mixedCovariance_zero E P Q V₀).trans h₀.symm)
    (fun s hs => mixedCovariance_derivative E P hQ V₀ hs) ?_ ht
  intro s hs
  apply (hR s hs).congr_deriv
  rw [hF s hs,star_eq_adjoint]
  noncomm_ring

end LowRankFiltering
