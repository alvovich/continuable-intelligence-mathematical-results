import PositiveRealizationOrder.StableRescaling
import PositiveRealizationOrder.Spectral
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Exact residues, three simple poles, and stability after rescaling -/

namespace PositiveRealizationOrder

open Polynomial
open scoped Polynomial

noncomputable section

private def upperResidue (u v : ℝ) : ℂ := ⟨u / 2, -v / 2⟩

private def upperPole (ρ r : ℝ) : ℂ := (ρ : ℂ) * (Complex.I * (r : ℂ))

private theorem residue_pair_expansion (u v : ℝ) (z : ℂ) :
    upperResidue u v * z + star (upperResidue u v) * star z = (↑(u * z.re + v * z.im) : ℂ) := by
  apply Complex.ext <;>
    simp [upperResidue, Complex.mul_re, Complex.mul_im] <;> ring

/-- The residues give exactly the original, geometrically rescaled moments. -/
theorem quarterTurn_residue_moments (ρ r w u v : ℝ) (j : ℕ) :
    (↑(rescaledImpulse ρ (signal r w u v) j) : ℂ) =
      (w : ℂ) * (ρ : ℂ) ^ j + upperResidue u v * upperPole ρ r ^ j +
        star (upperResidue u v) * (star (upperPole ρ r)) ^ j := by
  have starReal : star (ρ : ℂ) = (ρ : ℂ) := Complex.conj_ofReal ρ
  simp only [rescaledImpulse, signal, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
    upperPole, mul_pow, star_mul', starReal]
  have H := residue_pair_expansion u v (phase r j)
  simp only [Complex.ofReal_add, Complex.ofReal_mul] at H
  have hp : phase r j = Complex.I ^ j * (r : ℂ) ^ j := by rw [phase, mul_pow]
  have hs : star (phase r j) = star Complex.I ^ j * star (r : ℂ) ^ j := by
    rw [hp, star_mul', star_pow, star_pow]
  rw [← hp, ← hs]
  linear_combination -((ρ : ℂ) ^ j) * H

/-- Denominator after the three residue fractions are put over a common denominator. -/
noncomputable def residueDenominator (a b c : ℂ) : ℂ[X] :=
  (X - C a) * (X - C b) * (X - C c)

/-- Numerator of the three residue fractions over their common denominator. -/
noncomputable def residueNumerator (a b c w u v : ℂ) : ℂ[X] :=
  C w * (X - C b) * (X - C c) + C u * (X - C a) * (X - C c) +
    C v * (X - C a) * (X - C b)

/-- The factorized denominator equals the monic real-coefficient cubic in the note. -/
theorem quarterTurn_exact_rescaled_denominator (ρ r : ℝ) :
    residueDenominator ρ (upperPole ρ r) (star (upperPole ρ r)) =
      (X - C (ρ : ℂ)) * (X ^ 2 + C (((ρ : ℂ) * (r : ℂ)) ^ 2)) := by
  have hconj : star (upperPole ρ r) = -upperPole ρ r := by
    have hρ : star (ρ : ℂ) = (ρ : ℂ) := Complex.conj_ofReal ρ
    have hr : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    have hI : star Complex.I = -Complex.I := Complex.conj_I
    rw [upperPole, star_mul', star_mul', hρ, hr, hI, neg_mul, mul_neg]
  have hsq : upperPole ρ r ^ 2 = -((ρ : ℂ) * (r : ℂ)) ^ 2 := by
    rw [upperPole, mul_pow, mul_pow, Complex.I_sq]
    ring
  rw [residueDenominator, hconj, map_neg, map_pow]
  have h := congrArg (C : ℂ →+* ℂ[X]) hsq
  simp only [map_pow, map_neg] at h
  linear_combination -(X - C (ρ : ℂ)) * h

theorem residue_partial_fractions {a b c : ℂ} (w u v z : ℂ)
    (ha : z ≠ a) (hb : z ≠ b) (hc : z ≠ c) :
    (residueNumerator a b c w u v).eval z / (residueDenominator a b c).eval z =
      w / (z - a) + u / (z - b) + v / (z - c) := by
  simp only [residueNumerator, residueDenominator, eval_mul, eval_add, eval_sub, eval_C, eval_X]
  field_simp [sub_ne_zero.mpr ha, sub_ne_zero.mpr hb, sub_ne_zero.mpr hc]

private theorem hasSum_residue {a z : ℂ} (u : ℂ) (h : ‖a‖ < ‖z‖) :
    HasSum (fun j : ℕ => u * a ^ j / z ^ (j + 1)) (u / (z - a)) := by
  have hz : z ≠ 0 := by
    intro ez
    rw [ez, norm_zero] at h
    exact (not_lt_of_ge (norm_nonneg a)) h
  have hn : ‖a / z‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hz)]
    exact h
  have hza : z - a ≠ 0 := sub_ne_zero.mpr (fun e => (ne_of_lt h) (congrArg norm e).symm)
  have h₁ := (hasSum_geometric_of_norm_lt_one hn).mul_left (u / z)
  have hdiv : 1 - a / z = (z - a) / z := by field_simp
  have heq : u / z * (1 - a / z)⁻¹ = u / (z - a) := by
    rw [hdiv, inv_div]
    field_simp [hz, hza]
  rw [← heq]
  refine h₁.congr_fun fun j => ?_
  rw [div_pow, pow_succ]
  field_simp [hz]

/-- Outside the pole disk the literal rescaled Laurent series sums to the residue fraction. -/
theorem quarterTurn_hasSum_transfer (ρ r w u v : ℝ) {z : ℂ}
    (ha : ‖(ρ : ℂ)‖ < ‖z‖) (hb : ‖upperPole ρ r‖ < ‖z‖) :
    HasSum (fun j : ℕ => (↑(rescaledImpulse ρ (signal r w u v) j) : ℂ) / z ^ (j + 1))
      ((residueNumerator ρ (upperPole ρ r) (star (upperPole ρ r)) w
        (upperResidue u v) (star (upperResidue u v))).eval z /
        (residueDenominator ρ (upperPole ρ r) (star (upperPole ρ r))).eval z) := by
  have hc : ‖star (upperPole ρ r)‖ < ‖z‖ := by simpa only [norm_star] using hb
  rw [residue_partial_fractions w _ _ z
    (fun e => (ne_of_lt ha) (congrArg norm e).symm)
    (fun e => (ne_of_lt hb) (congrArg norm e).symm)
    (fun e => (ne_of_lt hc) (congrArg norm e).symm)]
  refine (((hasSum_residue w ha).add (hasSum_residue (upperResidue u v) hb)).add
    (hasSum_residue (star (upperResidue u v)) hc)).congr_fun (fun j => ?_)
  rw [quarterTurn_residue_moments, add_div, add_div]

private theorem residue_no_cancellation {a b c w u v : ℂ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hw : w ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∀ z, (residueDenominator a b c).eval z = 0 →
      (residueDenominator a b c).rootMultiplicity z = 1 ∧
      (residueNumerator a b c w u v).eval z ≠ 0 := by
  classical
  have h₁ : (X - C a) * (X - C b) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  have h₂ : residueDenominator a b c ≠ 0 := mul_ne_zero h₁ (X_sub_C_ne_zero _)
  intro z h
  have hz : z = a ∨ z = b ∨ z = c := by
    simpa only [residueDenominator, eval_mul, eval_sub, eval_C, eval_X, mul_eq_zero,
      sub_eq_zero, or_assoc] using h
  have hmul : (residueDenominator a b c).rootMultiplicity z =
      (if z = a then 1 else 0) + (if z = b then 1 else 0) + (if z = c then 1 else 0) := by
    unfold residueDenominator
    rw [rootMultiplicity_mul h₂, rootMultiplicity_mul h₁]
    simp only [rootMultiplicity_X_sub_C]
  rcases hz with rfl | rfl | rfl
  · refine ⟨by simpa [hab, hac] using hmul, ?_⟩
    simp [residueNumerator, hw, sub_ne_zero.mpr hab, sub_ne_zero.mpr hac]
  · refine ⟨by simpa [hab.symm, hbc] using hmul, ?_⟩
    simp [residueNumerator, hu, sub_ne_zero.mpr hab.symm, sub_ne_zero.mpr hbc]
  · refine ⟨by simpa [hac.symm, hbc.symm] using hmul, ?_⟩
    simp [residueNumerator, hv, sub_ne_zero.mpr hac.symm, sub_ne_zero.mpr hbc.symm]

/-- The stated quarter-turn transfer has precisely three simple, uncanceled poles.
For positive `ρ < 1` and `0 < r ≤ 1`, all three are strictly inside the unit disk. -/
theorem quarterTurn_exact_rescaled_poles {ρ r w u v : ℝ}
    (hρ : 0 < ρ) (hr : 0 < r) (hw : w ≠ 0) (huv : 0 < u ^ 2 + v ^ 2) :
    let a : ℂ := ρ
    let b := upperPole ρ r
    let c := star b
    (∀ z, (residueDenominator a b c).eval z = 0 ↔ z = a ∨ z = b ∨ z = c) ∧
    (∀ z, (residueDenominator a b c).eval z = 0 →
       (residueDenominator a b c).rootMultiplicity z = 1 ∧
       (residueNumerator a b c w (upperResidue u v) (star (upperResidue u v))).eval z ≠ 0) ∧
    (ρ < 1 → r ≤ 1 → ‖a‖ < 1 ∧ ‖b‖ < 1 ∧ ‖c‖ < 1) := by
  change _ ∧ _ ∧ _
  let b := upperPole ρ r
  have hb : b.im = ρ * r := by
    simp [b, upperPole, Complex.mul_im, Complex.mul_re]
  have hc : (star b).im = -(ρ * r) := by
    simpa only [Complex.star_def, Complex.conj_im] using congrArg Neg.neg hb
  have hp := mul_pos hρ hr
  have hab : (ρ : ℂ) ≠ b := by
    intro eq
    have := congrArg Complex.im eq
    simp only [Complex.ofReal_im, hb] at this
    linarith
  have hac : (ρ : ℂ) ≠ star b := by
    intro eq
    have := congrArg Complex.im eq
    simp only [Complex.ofReal_im, hc] at this
    linarith
  have hbc : b ≠ star b := by
    intro eq
    have := congrArg Complex.im eq
    rw [hb, hc] at this
    linarith
  have hu : upperResidue u v ≠ 0 := by
    intro h
    have h₁ := congrArg Complex.re h
    have h₂ := congrArg Complex.im h
    simp only [upperResidue, Complex.zero_re, Complex.zero_im] at h₁ h₂
    have h₃ : u = 0 := by linarith
    have h₄ : v = 0 := by linarith
    simp [h₃, h₄] at huv
  refine ⟨fun z => ?_, residue_no_cancellation hab hac hbc
    (by exact_mod_cast hw) hu (star_ne_zero.mpr hu), ?_⟩
  · simp only [residueDenominator, eval_mul, eval_sub, eval_C, eval_X,
      mul_eq_zero, sub_eq_zero, or_assoc]
  · intro hρ₁ hr₁
    have h : ρ * r < 1 := (mul_le_of_le_one_right hρ.le hr₁).trans_lt hρ₁
    simpa [upperPole, norm_mul, Complex.norm_real, abs_of_nonneg hρ.le, abs_of_nonneg hr.le]
      using (show ρ < 1 ∧ ρ * r < 1 ∧ ρ * r < 1 from ⟨hρ₁, h, h⟩)

end

end PositiveRealizationOrder
