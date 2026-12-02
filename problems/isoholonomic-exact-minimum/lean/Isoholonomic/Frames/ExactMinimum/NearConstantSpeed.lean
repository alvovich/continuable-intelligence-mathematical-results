import Isoholonomic.Frames.IsoholonomicBridge
import Isoholonomic.Frames.IsoholonomicTimeChange
import Mathlib.Tactic

/-! Transfer a lower bound on squared-speed energy to length without
requiring a positive speed for the original horizontal loop. -/

namespace Isoholonomic.NearConstantSpeed

open Matrix Set
open Isoholonomic.Frames
open IsoholonomicBridge IsoholonomicTimeChange
open scoped Interval

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
variable {P P' : ℝ → Matrix ι ι ℂ} {F F' : ℝ → Matrix ι κ ℂ}

theorem exists_reparametrized_loop_with_speed_bound (hL : HorizontalLoop P P' F F')
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R R' : ℝ → Matrix ι ι ℂ) (G G' : ℝ → Matrix ι κ ℂ),
      HorizontalLoop R R' G G' ∧ G 0 = F 0 ∧ G 1 = F 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ((G' t)ᴴ * G' t).trace.re ≤ (length P' + δ) ^ 2 := by
  let sp (t : ℝ) := ((F' (clamp t))ᴴ * F' (clamp t)).trace.re
  have hF'c : ∀ r i, Continuous (fun t => F' (clamp t) r i) :=
    fun r i => (hL.continuousOn_F' r i).comp_continuous continuous_clamp clamp_mem
  have hspe : sp = fun t => ∑ i, ∑ r, ‖F' (clamp t) r i‖ ^ 2 :=
    funext fun _ => trace_conjTranspose_mul_self_re _
  have hspc : Continuous sp := by
    rw [hspe]
    exact continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun r _ => ((hF'c r i).norm).pow 2
  have hsp0 (t : ℝ) : 0 ≤ sp t := by rw [hspe]; positivity
  have hlen : ∫ t in (0 : ℝ)..1, Real.sqrt (sp t) = length P' := by
    unfold length
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only [sp, clamp_of_mem ht, hL.speed_eq ht]
  obtain ⟨φ, φ', hφ, hφ'c, hm, hφ0, hφ1, hbound⟩ := time_change sp hspc hsp0 hδ
  rw [hlen] at hbound
  have hmaps : MapsTo φ (Icc (0 : ℝ) 1) (Icc 0 1) :=
    fun t ht => ⟨hφ0 ▸ hm ht.1, hφ1 ▸ hm ht.2⟩
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hφ t).continuousAt
  refine ⟨fun t => P (φ t), fun t => φ' t • P' (φ t), fun t => F (φ t),
    fun t => φ' t • F' (φ t), ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht i j
      exact (hL.hasDeriv_Q (φ t) (hmaps ht) i j).scomp t (hφ t).hasDerivWithinAt hmaps
    · intro i j
      exact hφ'c.continuousOn.smul ((hL.continuous_Q' i j).comp hφc.continuousOn hmaps)
    · intro t ht i j
      exact (hL.hasDeriv_F (φ t) (hmaps ht) i j).scomp t (hφ t).hasDerivWithinAt hmaps
    · exact fun t ht => hL.lift _ (hmaps ht)
    · exact fun t ht => hL.frame _ (hmaps ht)
    · intro t ht
      rw [Matrix.mul_smul, hL.horizontal _ (hmaps ht), smul_zero]
    · simpa only [hφ0, hφ1] using hL.closed
  · simp only [hφ0]
  · simp only [hφ1]
  · intro t ht
    have hsc : (((φ' t • F' (φ t))ᴴ) * (φ' t • F' (φ t))).trace.re =
        φ' t ^ 2 * sp (φ t) := by
      simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_smul, Complex.smul_re, smul_eq_mul, pow_two, sp, clamp_of_mem (hmaps ht)]
      ring
    rw [hsc]
    exact hbound t

end Isoholonomic.NearConstantSpeed

#print axioms Isoholonomic.NearConstantSpeed.exists_reparametrized_loop_with_speed_bound
