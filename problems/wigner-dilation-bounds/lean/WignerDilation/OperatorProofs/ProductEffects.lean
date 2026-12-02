import WignerDilation.OperatorProofs.OperatorEffects
import Mathlib.Analysis.CStarAlgebra.Fuglede
import Mathlib.Algebra.BigOperators.Ring.Finset

open WignerDilation.OperatorProofs.Support

namespace WignerDilation.OperatorProofs

open Finset
open scoped BigOperators IsMulCommutative

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private def signValue (b : Bool) : ℝ := if b then 1 else -1

omit [PartialOrder A] [StarOrderedRing A] in
private theorem signed_prod {S : Type*} [CommSemiring S] [Module ℝ S] [IsScalarTower ℝ S S]
    (f : ι → Bool → S) (ε : Signs ι) (i : ι) :
    sign ε i • (∏ j, f j (ε j)) =
      ∏ j, if j = i then signValue (ε j) • f j (ε j) else f j (ε j) := by
  rw [← Finset.mul_prod_erase _ (fun j ↦ f j (ε j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _
      (fun j ↦ if j = i then signValue (ε j) • f j (ε j) else f j (ε j))
      (Finset.mem_univ i), if_pos rfl]
  change signValue (ε i) • (f i (ε i) * _) = (signValue (ε i) • f i (ε i)) * _
  rw [← smul_mul_assoc]
  apply congrArg (fun z : S ↦ (signValue (ε i) • f i (ε i)) * z)
  apply Finset.prod_congr rfl
  intro j hj
  rw [if_neg (Finset.ne_of_mem_erase hj)]

/-- Pairwise commuting self-adjoint contractions possess a parent, obtained by multiplying
their two positive binary effects for every sign vertex. -/
theorem operatorJoint_of_commuting_selfAdjointContractions (T : ι → A)
    (hsa : ∀ i, IsSelfAdjoint (T i)) (hcomm : ∀ i j, Commute (T i) (T j))
    (hnorm : ∀ i, ‖T i‖ ≤ 1) :
    ∃ E, OperatorJoint T E := by
  let B := Algebra.adjoin ℝ (Set.range T)
  have : IsMulCommutative B := by
    apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hcomm i j
  let t (i : ι) : B := ⟨T i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let f (i : ι) (b : Bool) : B := (2 : ℝ)⁻¹ • (1 + signValue b • t i)
  have hf (i : ι) : ∑ b : Bool, f i b = 1 := by
    rw [Fintype.sum_bool]
    simp only [f, signValue, Bool.false_eq_true, if_false, if_true, one_smul, neg_smul]
    rw [← smul_add, ← add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℝ, smul_smul]
    norm_num
  have hg (i : ι) : ∑ b : Bool, signValue b • f i b = t i := by
    rw [Fintype.sum_bool]
    simp only [f, signValue, Bool.false_eq_true, if_false, if_true, one_smul, neg_smul]
    rw [← smul_neg, ← smul_add]
    have h : (1 + t i) + -(1 + -(t i)) = (2 : ℝ) • t i := by
      rw [two_smul]
      abel
    rw [h, smul_smul]
    norm_num
  have hfpos (i : ι) (b : Bool) : 0 ≤ ((f i b : B) : A) := by
    have hn : IsSelfAdjoint (-(signValue b • T i : A)) :=
      ((IsSelfAdjoint.all (signValue b)).smul (hsa i)).neg
    have h₂ : -(signValue b • T i : A) ≤ 1 := by
      refine hn.le_algebraMap_norm_self.trans ?_
      have hb : ‖signValue b‖ = 1 := by cases b <;> norm_num [signValue]
      rw [norm_neg, norm_smul, hb, one_mul]
      simpa [Algebra.algebraMap_eq_smul_one] using
        (smul_le_smul_of_nonneg_right (hnorm i) (zero_le_one (α := A)))
    change 0 ≤ (2 : ℝ)⁻¹ • (1 + signValue b • T i)
    exact smul_nonneg (by norm_num) (by simpa [sub_neg_eq_add] using sub_nonneg.mpr h₂)
  let Q (ε : Signs ι) : B := ∏ j, f j (ε j)
  refine ⟨fun ε => (Q ε : A), ?_, ?_, ?_⟩
  · intro ε
    have hprod (s : Finset ι) : 0 ≤ (((∏ j ∈ s, f j (ε j)) : B) : A) := by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Subalgebra.coe_mul]
        exact (Commute.all (f a (ε a)) (∏ j ∈ s, f j (ε j))).map B.val
          |>.mul_nonneg (hfpos a (ε a)) ih
    exact hprod Finset.univ
  · have htotal : (∑ ε, Q ε) = 1 := by
      unfold Q
      rw [← Fintype.prod_sum]
      simp only [hf, Finset.prod_const_one]
    exact_mod_cast congrArg (fun x : B => (x : A)) htotal
  · intro i
    have hmoment : ∑ ε, sign ε i • Q ε = t i := by
      simp only [Q, signed_prod]
      rw [← Fintype.prod_sum
        (fun j (b : Bool) ↦ if j = i then signValue b • f j b else f j b)]
      have hb (j : ι) : (∑ b, if j = i then signValue b • f j b else f j b) =
          if j = i then t i else 1 := by
        by_cases h : j = i
        · subst j
          simpa using hg i
        · simpa [h] using hf j
      simp_rw [hb]
      simp
    have hm := congrArg B.val hmoment
    simp only [map_sum, AlgHom.map_smul_of_tower] at hm
    exact hm

end WignerDilation.OperatorProofs
