import OjaSubspaceTracking.MatrixField
import OjaSubspaceTracking.FundSol
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace OjaSubspaceTracking

open Set Matrix Filter MeasureTheory intervalIntegral
open scoped Matrix.Norms.Frobenius Topology

noncomputable section

private theorem primitive_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {a b t : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun u ↦ ∫ x in a..u, f x) (f t) t := by
  let g : ℝ → E := fun u ↦ f (projIcc a b hab u)
  have hg : Continuous g := hf.domRestrict.comp continuous_projIcc
  have heq (u : ℝ) (hu : u ∈ Icc a b) : g u = f u := by
    simp only [g, projIcc_of_mem hab hu]
  have hint (u : ℝ) (hu : u ∈ Icc a b) :
      (∫ x in a..u, f x) = ∫ x in a..u, g x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu.1]
    exact fun v hv ↦ (heq v ⟨hv.1, hv.2.trans hu.2⟩).symm
  have hD := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a t)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  rw [heq t ⟨ht.1.le, ht.2.le⟩] at hD
  exact hD.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) hint)

variable {r : Type*} [Fintype r] [DecidableEq r]

set_option backward.isDefEq.respectTransparency false in
/-- On every selected compact interval the continuous matrix equation and its inverse equation
have full derivatives, with the prescribed initial invertible matrix. -/
theorem exists_local_linear_inverse_pair {H : ℝ → Matrix r r ℂ} {a b : ℝ}
    (hab : a ≤ b) (hH : ContinuousOn H (Ici a))
    {S₀ Q₀ : Matrix r r ℂ} (h₀ : Q₀ * S₀ = 1) :
    ∃ S Q : ℝ → Matrix r r ℂ, S a = S₀ ∧ Q a = Q₀ ∧
      ∀ t ∈ Icc a b, EntryDerivative S (H t * S t) t ∧
        EntryDerivative Q (-(Q t * H t)) t ∧ Q t * S t = 1 ∧ S t * Q t = 1 := by
  let f := fun t : ℝ ↦ -H (max a t)
  have hf : Continuous f := (hH.comp_continuous (continuous_const.max continuous_id)
    (fun t ↦ le_max_left a t)).neg
  have hI : a - 1 ≤ b + 1 := by linarith
  let E := Icc (a - 1) (b + 1)
  let Φ := Classical.choice (OjaSubspaceTracking.exists_fundamentalSolution
    hI (hf.intervalIntegrable (a - 1) (b + 1)))
  have hA : a ∈ E := ⟨by linarith, by linarith⟩
  let S (t : ℝ) := Φ.sol t * Φ.inv a * S₀
  let Q (t : ℝ) := Q₀ * Φ.sol a * Φ.inv t
  have hS : S a = S₀ := by
    dsimp only [S]
    rw [Φ.sol_mul_inv a hA, one_mul]
  have hQ : Q a = Q₀ := by
    dsimp only [Q]
    rw [Matrix.mul_assoc, Φ.sol_mul_inv a hA, mul_one]
  have hΦd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt Φ.sol (H t * Φ.sol t) t := by
    have hc : ContinuousOn (fun t ↦ f t * Φ.sol t) E :=
      hf.continuousOn.mul (by
        simpa only [uIcc_of_le hI] using Φ.sol_absCont.continuousOn)
    have ht' : t ∈ Ioo (a - 1) (b + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd := (hasDerivAt_const t (1 : Matrix r r ℂ)).sub (primitive_of_continuousOn hI hc ht')
    have heq : Φ.sol =ᶠ[𝓝 t] fun u ↦ 1 - ∫ v in (a - 1)..u, f v * Φ.sol v :=
      Filter.eventually_of_mem (Icc_mem_nhds ht'.1 ht'.2) (Φ.sol_eq ·)
    have h := hd.congr_of_eventuallyEq heq
    simpa only [zero_sub, f, max_eq_right ht.1, neg_mul, neg_neg] using h
  have hΨd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt Φ.inv (-(Φ.inv t * H t)) t := by
    have hc : ContinuousOn (fun t ↦ Φ.inv t * f t) E :=
      (by simpa only [uIcc_of_le hI] using Φ.inv_absCont.continuousOn :
        ContinuousOn Φ.inv E).mul hf.continuousOn
    have ht' : t ∈ Ioo (a - 1) (b + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd := (hasDerivAt_const t (1 : Matrix r r ℂ)).add (primitive_of_continuousOn hI hc ht')
    have heq : Φ.inv =ᶠ[𝓝 t] fun u ↦ 1 + ∫ v in (a - 1)..u, Φ.inv v * f v :=
      Filter.eventually_of_mem (Icc_mem_nhds ht'.1 ht'.2) (Φ.inv_eq ·)
    have h := hd.congr_of_eventuallyEq heq
    simpa only [zero_add, f, max_eq_right ht.1, mul_neg] using h
  refine ⟨S, Q, hS, hQ, fun t ht ↦ ?_⟩
  have ht' : t ∈ E := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hSQ : Q t * S t = 1 := by
    dsimp only [Q, S]
    calc
      _ = Q₀ * Φ.sol a * (Φ.inv t * Φ.sol t) * Φ.inv a * S₀ := by noncomm_ring
      _ = _ := by rw [Φ.inv_mul_sol t ht', mul_one, Matrix.mul_assoc Q₀ (Φ.sol a),
          Φ.sol_mul_inv a hA, mul_one, h₀]
  refine ⟨EntryDerivative.of_hasDerivAt ?_, EntryDerivative.of_hasDerivAt ?_,
    hSQ, mul_eq_one_comm.mp hSQ⟩
  · simpa only [S, Matrix.mul_assoc] using ((hΦd t ht).mul_const (Φ.inv a)).mul_const S₀
  · simpa only [Q, Matrix.mul_neg, Matrix.mul_assoc] using
      (hΨd t ht).const_mul (Q₀ * Φ.sol a)

end

end OjaSubspaceTracking
