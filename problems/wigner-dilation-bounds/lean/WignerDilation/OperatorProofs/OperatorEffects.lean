import WignerDilation.OperatorProofs.Signs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.NoncommRing

open WignerDilation.OperatorProofs.Support

namespace WignerDilation.OperatorProofs

open scoped BigOperators
open Finset

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Positive sign effects with total mass the identity and prescribed signed moments. -/
structure OperatorJoint (Z : ι → A) (E : Signs ι → A) : Prop where
  positive : ∀ ε, 0 ≤ E ε
  total : ∑ ε, E ε = 1
  moment : ∀ i, ∑ ε, sign ε i • E ε = Z i

noncomputable def cubeCard (ι : Type*) [Fintype ι] [DecidableEq ι] : ℝ :=
  Fintype.card (Signs ι)

theorem cubeCard_pos : 0 < cubeCard ι := by
  unfold cubeCard
  positivity

theorem operator_real_smul_nonneg {s : ℝ} {T : A} (hs : 0 ≤ s) (hT : 0 ≤ T) :
    0 ≤ s • T := smul_nonneg hs hT

/-- A signed linear combination in the original (possibly noncommutative) operator algebra. -/
noncomputable def operatorSignedSum (Z : ι → A) (ε : Signs ι) : A :=
  ∑ i, sign ε i • Z i

/-- The quadratic sign effects with an operator-valued residual. -/
noncomputable def operatorSquareSumEffects (Z : ι → A) (ε : Signs ι) : A :=
  (2 * cubeCard ι)⁻¹ •
    ((1 + operatorSignedSum Z ε) * (1 + operatorSignedSum Z ε) +
      (1 - ∑ i, Z i * Z i))

omit [DecidableEq ι] [PartialOrder A] [StarOrderedRing A] in
private theorem opSignedSum_mul (Z W : ι → A) (ε : Signs ι) :
    operatorSignedSum Z ε * operatorSignedSum W ε =
      ∑ i, ∑ j, (sign ε i * sign ε j) • (Z i * W j) := by
  simp only [operatorSignedSum, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (sign ε j)]

omit [PartialOrder A] [StarOrderedRing A] in
theorem sum_opSignedSum_mul (Z W : ι → A) :
    (∑ ε : Signs ι, operatorSignedSum Z ε * operatorSignedSum W ε) =
      cubeCard ι • ∑ i, Z i * W i := by
  simp only [opSignedSum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, sum_sign_pair, ite_smul, zero_smul]
  simp [cubeCard]

omit [PartialOrder A] [StarOrderedRing A] in
theorem sum_sign_smul_opSignedSum_mul (Z W : ι → A) (i : ι) :
    ∑ ε : Signs ι, sign ε i • (operatorSignedSum Z ε * operatorSignedSum W ε) = 0 := by
  simp only [opSignedSum_mul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← mul_assoc, sum_sign_triple, zero_smul]
  simp

omit [PartialOrder A] [StarOrderedRing A] in
theorem sum_const_op (x : A) : (∑ _ : Signs ι, x) = cubeCard ι • x := by
  rw [Finset.sum_const, Finset.card_univ, cubeCard, Nat.cast_smul_eq_nsmul]

omit [DecidableEq ι] [PartialOrder A] [StarOrderedRing A] in
private theorem opSignedSum_sa {Z : ι → A} (hZ : ∀ i, IsSelfAdjoint (Z i)) (ε : Signs ι) :
    IsSelfAdjoint (operatorSignedSum Z ε) := by
  change star (operatorSignedSum Z ε) = operatorSignedSum Z ε
  simp only [operatorSignedSum, star_sum, star_smul, star_trivial, fun i => (hZ i).star_eq]

/-- The operator residual and the quadratic effects give the complete sign parent in any
unital C-star algebra, including the bounded operators on a complex Hilbert space. -/
theorem operatorSquareSumEffects_joint {Z : ι → A}
    (hZ : ∀ i, IsSelfAdjoint (Z i)) (hR : 0 ≤ 1 - ∑ i, Z i * Z i) :
    OperatorJoint Z (operatorSquareSumEffects Z) := by
  let R := 1 - ∑ i, Z i * Z i
  let raw (ε : Signs ι) := (1 + operatorSignedSum Z ε) * (1 + operatorSignedSum Z ε) + R
  have hp : 0 < 2 * cubeCard ι := mul_pos (by norm_num) cubeCard_pos
  have he (ε : Signs ι) :
      raw ε = 1 + operatorSignedSum Z ε + operatorSignedSum Z ε +
        operatorSignedSum Z ε * operatorSignedSum Z ε + R := by
    dsimp [raw]
    noncomm_ring
  have htotal : ∑ ε, raw ε = (2 * cubeCard ι) • (1 : A) := by
    have hs : ∑ ε : Signs ι, operatorSignedSum Z ε = 0 := BinarySigns.sum_combination Z
    simp only [he, Finset.sum_add_distrib, sum_const_op, hs, add_zero,
      sum_opSignedSum_mul, R, smul_sub]
    rw [two_mul (cubeCard ι), add_smul]
    abel
  have hm (i : ι) : ∑ ε, sign ε i • raw ε = (2 * cubeCard ι) • Z i := by
    have hs : ∑ ε : Signs ι, sign ε i • operatorSignedSum Z ε = cubeCard ι • Z i :=
      BinarySigns.sum_sign_combination Z i
    simp only [he, smul_add, Finset.sum_add_distrib, hs, sum_sign_smul_opSignedSum_mul,
      ← Finset.sum_smul, sum_sign, zero_smul, zero_add, add_zero]
    rw [two_mul (cubeCard ι), add_smul]
  constructor
  · intro ε
    change 0 ≤ (2 * cubeCard ι)⁻¹ • raw ε
    have hS := (IsSelfAdjoint.one (R := A)).add (opSignedSum_sa hZ ε)
    have hs := star_mul_self_nonneg (1 + operatorSignedSum Z ε)
    rw [hS.star_eq] at hs
    exact smul_nonneg (inv_nonneg.mpr hp.le) (add_nonneg hs hR)
  · change (∑ ε, (2 * cubeCard ι)⁻¹ • raw ε) = 1
    simp only [← Finset.smul_sum, htotal, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  · intro i
    change (∑ ε, sign ε i • ((2 * cubeCard ι)⁻¹ • raw ε)) = Z i
    simp_rw [smul_comm (sign _ i) ((2 * cubeCard ι)⁻¹)]
    rw [← Finset.smul_sum, hm, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]

omit [StarOrderedRing A] in
/-- The positive binary marginals of the parent are the effects (I + Zᵢ)/2. -/
theorem OperatorJoint.marginal {Z : ι → A} {E : Signs ι → A} (h : OperatorJoint Z E) (i : ι) :
    (∑ ε, if ε i then E ε else 0) = (2 : ℝ)⁻¹ • (1 + Z i) := by
  have hm := BinarySigns.marginal_sign_identity E i
  rw [h.total] at hm
  change (∑ ε, sign ε i • E ε) = _ at hm
  rw [h.moment i] at hm
  have hh : (2 : ℝ) • (∑ ε, if ε i then E ε else 0) = 1 + Z i := by
    rw [eq_sub_iff_add_eq] at hm
    simpa only [add_comm] using hm.symm
  rw [← hh, smul_smul]
  norm_num

end WignerDilation.OperatorProofs
