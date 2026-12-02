import WignerDilation.OperatorProofs.WickCoordinates
import WignerDilation.OperatorProofs.GUETraceIntegrable
import Mathlib.Algebra.BigOperators.Ring.Finset

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv MeasureTheory ProbabilityTheory

open scoped ENNReal

variable {Ω D I : Type*} [MeasurableSpace Ω] [Fintype D] [Fintype I] {μ : Measure Ω}

omit [Fintype D] [Fintype I] in
private theorem gaussian_coordinate_product_memLp [IsFiniteMeasure μ]
    (X : I → Ω → ℝ) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ) (c : D → I)
    (S : Finset D) (q : ℝ≥0∞) (hq : q ≠ ⊤) :
    MemLp (fun ω ↦ ∏ e ∈ S, (X (c e) ω : ℂ)) q μ := by
  classical
  induction S using Finset.induction_on generalizing q with
  | empty => simpa only [Finset.prod_empty] using memLp_const (1 : ℂ)
  | @insert e S he ih =>
    simp only [Finset.prod_insert he]
    exact memLp_mul_all_finite_exponents
      (fun p hp ↦ Complex.ofRealCLM.comp_memLp' ((hX (c e)).hasGaussianLaw.memLp hp))
      ih q hq

omit [Fintype I] in
open Classical in
private theorem cardinal_pairing_indicator (c : D → I) :
    (Nat.card {sigma : Perm D // IsWickPair sigma ∧ ∀ x, c (sigma x) = c x} : ℂ) =
      ∑ a : {sigma : Perm D // IsWickPair sigma},
        if ∀ x : D, c (a.1 x) = c x then (1 : ℂ) else 0 := by
  classical
  have hc : {sigma : Perm D // IsWickPair sigma ∧ ∀ x, c (sigma x) = c x} ≃
      {a : {sigma : Perm D // IsWickPair sigma} // ∀ x, c (a.1 x) = c x} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun sigma : Perm D ↦ IsWickPair sigma)
      (fun sigma ↦ ∀ x, c (sigma x) = c x)).symm
  rw [Nat.card_congr hc, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

open Classical in
/-- Exact Wick expansion for arbitrary complex linear forms of the actual real coordinates. -/
theorem integral_gaussian_linearForms_eq_sum_pairings [IsFiniteMeasure μ]
    (X : I → Ω → ℝ) (hInd : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ)
    (B : D → I → ℂ) :
    ∫ ω, ∏ e, ∑ i, (X i ω : ℂ) * B e i ∂μ =
      ∑ a : {sigma : Perm D // IsWickPair sigma}, ∑ c : D → I,
        if ∀ e : D, c (a.1 e) = c e then ∏ e, B e (c e) else 0 := by
  classical
  simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [integral_finsetSum]
  · have hTerm (c : D → I) :
        (∫ ω, (∏ e, (X (c e) ω : ℂ)) * (∏ e, B e (c e)) ∂μ) =
          (∑ a : {sigma : Perm D // IsWickPair sigma},
            if ∀ e : D, c (a.1 e) = c e then (1 : ℂ) else 0) * (∏ e, B e (c e)) := by
      rw [integral_mul_const]
      congr 1
      simp_rw [← Complex.ofReal_prod, integral_complex_ofReal,
        integral_prod_gaussian_coordinates X c hInd hX]
      exact cardinal_pairing_indicator c
    simp_rw [hTerm, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp
  · intro c _
    have hi := memLp_one_iff_integrable.mp
      (gaussian_coordinate_product_memLp X hX c Finset.univ 1 ENNReal.one_ne_top)
    exact hi.mul_const _

end WignerDilation.OperatorProofs
