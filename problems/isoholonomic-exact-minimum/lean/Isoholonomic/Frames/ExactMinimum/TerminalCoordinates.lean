import Isoholonomic.Frames.ExactMinimum.ControlModel
import Isoholonomic.Frames.ExactMinimum.EndpointConstraint
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic

/-! Real endpoint coordinates that fix the first columns of a unitary matrix
and leave the complementary endpoint free. -/

namespace Isoholonomic.TerminalCoordinates

open Matrix
open scoped Matrix.Norms.Frobenius
open Isoholonomic.ControlModel

variable {κ ν : Type*} [Fintype κ] [Fintype ν]

abbrev Ambient (κ ν : Type*) := Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ
abbrev AmbientCoordinates (κ ν : Type*) := Coupling (κ ⊕ ν) (κ ⊕ ν)

/-- The terminal coordinates keep the skew part of the upper diagonal block
and the lower-left block. The complementary diagonal block is free. -/
noncomputable def terminalRaw (M : Ambient κ ν) : Ambient κ ν :=
  Matrix.fromBlocks ((1 / 2 : ℝ) • (M.toBlocks₁₁ - M.toBlocks₁₁ᴴ))
    (-M.toBlocks₂₁ᴴ) M.toBlocks₂₁ 0

omit [Fintype κ] [Fintype ν] in
theorem terminalRaw_skew (M : Ambient κ ν) : (terminalRaw M)ᴴ = -terminalRaw M := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [terminalRaw, one_div, conjTranspose_apply, fromBlocks_apply₁₁, Matrix.smul_apply,
      Matrix.sub_apply, RCLike.star_def, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_ofNat, star_mul', star_inv₀, star_ofNat, star_sub,
      RingHomCompTriple.comp_apply, RingHom.id_apply, Matrix.neg_apply, Complex.ext_iff,
      Complex.mul_re, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat, div_self_mul_self',
      Complex.sub_re, Complex.conj_re, Complex.inv_im, Complex.im_ofNat, neg_zero, zero_div,
      Complex.sub_im, Complex.conj_im, zero_mul, sub_zero, Complex.neg_re, sub_neg_eq_add,
      Complex.mul_im, add_zero, Complex.neg_im, fromBlocks_apply₂₁, fromBlocks_apply₁₂, neg_neg,
      star_neg, fromBlocks_apply₂₂, Matrix.zero_apply, star_zero]
  all_goals (constructor <;> first | trivial | ring)

omit [Fintype κ] [Fintype ν] in
theorem terminalRaw_normal (M : Ambient κ ν) : (terminalRaw M).toBlocks₂₂ = 0 := by
  simp [terminalRaw]

/-- The endpoint map is real-linear in the ambient matrix before composition
with the endpoint of the control equation. -/
noncomputable def terminalRawCLM : Ambient κ ν →L[ℝ] Ambient κ ν :=
  (show Ambient κ ν →ₗ[ℝ] Ambient κ ν from
    { toFun := terminalRaw
      map_add' := fun X Y => by
        ext i j
        rcases i with i | i <;> rcases j with j | j <;>
          simp only [terminalRaw, one_div, toBlocks₁₁, Matrix.add_apply, toBlocks₂₁,
            fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.sub_apply, of_apply, conjTranspose_apply,
            star_add, RCLike.star_def, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat,
            Complex.ext_iff, Complex.mul_re, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat,
            div_self_mul_self', Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.inv_im,
            Complex.im_ofNat, neg_zero, zero_div, Complex.sub_im, Complex.add_im, Complex.conj_im,
            zero_mul, sub_zero, sub_neg_eq_add, Complex.mul_im, add_zero, fromBlocks_apply₁₂,
            Matrix.neg_apply, neg_add_rev, Complex.neg_re, Complex.neg_im, neg_neg,
            fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply]
        all_goals (constructor <;> first | trivial | ring)
      map_smul' := fun c X => by
        ext i j
        rcases i with i | i <;> rcases j with j | j <;>
          simp only [terminalRaw, one_div, toBlocks₁₁, Matrix.smul_apply, Complex.real_smul,
            toBlocks₂₁, fromBlocks_apply₁₁, Matrix.sub_apply, of_apply, conjTranspose_apply,
            star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_inv,
            Complex.ofReal_ofNat, RingHom.id_apply, Complex.ext_iff, Complex.mul_re, Complex.inv_re,
            Complex.re_ofNat, Complex.normSq_ofNat, div_self_mul_self', Complex.sub_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re,
            Complex.conj_im, mul_neg, neg_zero, Complex.inv_im, Complex.im_ofNat, zero_div,
            Complex.sub_im, Complex.mul_im, add_zero, sub_neg_eq_add, fromBlocks_apply₁₂,
            Matrix.neg_apply, smul_neg, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
            smul_zero]
        all_goals (constructor <;> first | trivial | ring) }).toContinuousLinearMap

omit [Fintype κ] [Fintype ν] in
/-- At a vanishing endpoint coordinate, the upper block is Hermitian and
the lower-left block vanishes. -/
theorem blocks_of_terminalRaw_eq_zero {M : Ambient κ ν} (h : terminalRaw M = 0) :
    M.toBlocks₁₁ᴴ = M.toBlocks₁₁ ∧ M.toBlocks₂₁ = 0 := by
  have h₁ : (1 / 2 : ℝ) • (M.toBlocks₁₁ - M.toBlocks₁₁ᴴ) = 0 := by
    have h' := congrArg Matrix.toBlocks₁₁ h
    rw [show (0 : Ambient κ ν).toBlocks₁₁ = 0 from rfl] at h'
    simpa only [terminalRaw, Matrix.toBlocks_fromBlocks₁₁] using h' 
  have h₂ : M.toBlocks₂₁ = 0 := by
    have h' := congrArg Matrix.toBlocks₂₁ h
    rw [show (0 : Ambient κ ν).toBlocks₂₁ = 0 from rfl] at h'
    simpa only [terminalRaw, Matrix.toBlocks_fromBlocks₂₁] using h' 
  constructor
  · have hdiff : M.toBlocks₁₁ - M.toBlocks₁₁ᴴ = 0 :=
      (smul_eq_zero.mp h₁).resolve_left (by norm_num)
    exact (sub_eq_zero.mp hdiff).symm
  · exact h₂


variable [DecidableEq κ] [DecidableEq ν]

/-- For a nearby unitary matrix, vanishing terminal coordinates fix precisely
the first columns. The invertible upper block plus the identity is the local condition. -/
theorem blocks_eq_endpoint_of_terminalRaw_eq_zero {M : Ambient κ ν}
    (hM : Mᴴ * M = 1) (hUnit : IsUnit (M.toBlocks₁₁ + 1)) (h : terminalRaw M = 0) :
    M.toBlocks₁₁ = 1 ∧ M.toBlocks₂₁ = 0 := by
  obtain ⟨hHerm, hzero⟩ := blocks_of_terminalRaw_eq_zero h
  have htop := congrArg Matrix.toBlocks₁₁ hM
  have hGram : M.toBlocks₁₁ᴴ * M.toBlocks₁₁ = 1 := by
    conv_lhs at htop => rw [← Matrix.fromBlocks_toBlocks M, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁]
    rw [hzero, Matrix.conjTranspose_zero, Matrix.zero_mul, add_zero] at htop
    have hI : (1 : Ambient κ ν).toBlocks₁₁ = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.toBlocks₁₁, Matrix.one_apply, hij]
    rw [hI] at htop
    exact htop
  have hsquare : M.toBlocks₁₁ * M.toBlocks₁₁ = 1 := by
    rw [hHerm] at hGram
    exact hGram
  have hprod : (M.toBlocks₁₁ - 1) * (M.toBlocks₁₁ + 1) = 0 := by
    rw [sub_mul, mul_add, hsquare, mul_one, one_mul]
    abel
  obtain ⟨U, hU⟩ := hUnit
  have htopOne : M.toBlocks₁₁ - 1 = 0 := by
    calc
      _ = ((M.toBlocks₁₁ - 1) * (M.toBlocks₁₁ + 1)) * (↑U⁻¹ : Matrix κ κ ℂ) := by
        rw [hU.symm, Matrix.mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [hprod, zero_mul]
  exact ⟨sub_eq_zero.mp htopOne, hzero⟩


/-- Upper-left compression is a bounded real-linear map. -/
noncomputable def topCLM : Ambient κ ν →L[ℝ] Matrix κ κ ℂ :=
  (show Ambient κ ν →ₗ[ℝ] Matrix κ κ ℂ from
    { toFun := Matrix.toBlocks₁₁
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

omit [Fintype ν] in
/-- The local invertibility condition used by the terminal coordinate chart
holds in a neighborhood of the identity. -/
theorem top_add_one_unit_near_identity [Finite ν] :
    ∀ᶠ M : Ambient κ ν in nhds (1 : Ambient κ ν), IsUnit (M.toBlocks₁₁ + 1) := by
  let := Fintype.ofFinite ν
  have hI : (1 : Ambient κ ν).toBlocks₁₁ = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.toBlocks₁₁, Matrix.one_apply, hij]
  have htwo : IsUnit ((1 : Matrix κ κ ℂ) + 1) := by
    have hz : IsUnit (2 : ℂ) := isUnit_iff_ne_zero.mpr (by norm_num)
    have hmap := hz.map (algebraMap ℂ (Matrix κ κ ℂ))
    simpa only [map_ofNat, one_add_one_eq_two] using hmap
  have hc : Continuous (fun M : Ambient κ ν => topCLM M + (1 : Matrix κ κ ℂ)) :=
    topCLM.continuous.add continuous_const
  have hopen : IsOpen {M : Ambient κ ν | IsUnit (topCLM M + (1 : Matrix κ κ ℂ))} :=
    Units.isOpen.preimage hc
  apply hopen.mem_nhds
  change IsUnit ((1 : Ambient κ ν).toBlocks₁₁ + 1)
  rwa [hI]

end Isoholonomic.TerminalCoordinates

#print axioms Isoholonomic.TerminalCoordinates.terminalRaw_skew
#print axioms Isoholonomic.TerminalCoordinates.blocks_of_terminalRaw_eq_zero

#print axioms Isoholonomic.TerminalCoordinates.blocks_eq_endpoint_of_terminalRaw_eq_zero

#print axioms Isoholonomic.TerminalCoordinates.top_add_one_unit_near_identity
