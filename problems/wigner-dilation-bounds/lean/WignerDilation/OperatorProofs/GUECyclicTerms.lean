import WignerDilation.OperatorProofs.GUEWickEntries
import WignerDilation.OperatorProofs.CycleAssignments

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv MeasureTheory ProbabilityTheory

variable {D C V : Type*} {a gamma : Perm D}

private theorem pair_members_cases (h : IsWickPair a) (x : D) :
    ∃ q : PairOrbit a, x = pairOrbitRep q ∨ x = a (pairOrbitRep q) := by
  obtain ⟨⟨q,b⟩, hh⟩ := (wickDartEquiv h).surjective x
  use q
  cases b
  · exact Or.inl hh.symm
  · exact Or.inr hh.symm

/-- The Wick covariance constraints are exactly preservation of colors along the
paired darts and constancy of matrix vertex labels on rotation cycles. -/
theorem wick_cycle_constraints_iff (ha : IsWickPair a) (c : D → C) (v : D → V) :
    (∀ q : PairOrbit a,
      let x := pairOrbitRep q
      let y := a x
      c x = c y ∧ v x = v (gamma y) ∧ v (gamma x) = v y) ↔
      (∀ x, c (a x) = c x) ∧ ∀ x, v ((gamma * a) x) = v x := by
  have inv (x : D) : a (a x) = x := by
    simpa only [pow_two, Perm.mul_apply, Perm.one_apply] using
      congrArg (fun f : Perm D ↦ f x) ha.1
  constructor
  · intro h
    constructor
    · intro x
      obtain ⟨q, hx | hx⟩ := pair_members_cases ha x
      · rw [hx]
        exact (h q).1.symm
      · rw [hx, inv]
        exact (h q).1
    · intro x
      rw [Perm.mul_apply]
      obtain ⟨q, hx | hx⟩ := pair_members_cases ha x
      · rw [hx]
        exact (h q).2.1.symm
      · rw [hx, inv]
        exact (h q).2.2
  · intro ⟨hc, hv⟩ q
    let x := pairOrbitRep q
    have h₁ := hv x
    have h₂ := hv (a x)
    simp only [Perm.mul_apply, inv] at h₁ h₂
    exact ⟨(hc x).symm, h₁.symm, h₂⟩

open Classical in
/-- The original N^{-p} Wick factor depends only on the number of pairs, not the pairing. -/
theorem wick_cyclic_product {d N p : ℕ} (h : IsWickPair a) [Fintype D]
    (hD : Fintype.card D = 2 * p) (c : D → Fin d) (v : D → Fin N) :
    (∏ q : PairOrbit a,
      let x := pairOrbitRep q
      let y := a x
      if c x = c y ∧ v x = v (gamma y) ∧ v (gamma x) = v y then (N : ℂ)⁻¹ else 0) =
      if (∀ x, c (a x) = c x) ∧ ∀ x, v ((gamma * a) x) = v x then ((N : ℂ)⁻¹) ^ p else 0 := by
  classical
  have hc : Fintype.card (PairOrbit a) = p := by
    have hh := Fintype.card_congr (wickDartEquiv h)
    rw [Fintype.card_prod, Fintype.card_bool, hD] at hh
    omega
  by_cases he : (∀ x, c (a x) = c x) ∧ ∀ x, v ((gamma * a) x) = v x
  · rw [if_pos he]
    have hp := (wick_cycle_constraints_iff (gamma := gamma) h c v).mpr he
    simp [hp, hc]
  · rw [if_neg he]
    have hn := mt (wick_cycle_constraints_iff (gamma := gamma) h c v).mp he
    obtain ⟨q, hq⟩ := not_forall.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)

open Classical in
/-- Exact Wick expansion around the original cyclic matrix word. -/
theorem integral_gue_cyclic_word {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d N p : ℕ} [Fintype D] (hD : Fintype.card D = 2 * p)
    (g : (Fin d × (Fin N × Fin N)) → Ω → ℝ) (hI : iIndepFun g μ)
    (hg : ∀ s, HasLaw (g s) (gaussianReal 0 1) μ) (c : D → Fin d) (v : D → Fin N) :
    ∫ ω, ∏ e, gueMatrix (fun s ↦ g (c e,s) ω) (v e) (v (gamma e)) ∂μ =
      ∑ pa : {a : Perm D // IsWickPair a},
        if (∀ x, c (pa.1 x) = c x) ∧ ∀ x, v ((gamma * pa.1) x) = v x
        then ((N : ℂ)⁻¹) ^ p else 0 := by
  rw [integral_gue_entry_product_eq_pairings g hI hg c v (fun e ↦ v (gamma e))]
  exact Finset.sum_congr rfl fun pa _ ↦ wick_cyclic_product pa.2 hD c v

end WignerDilation.OperatorProofs
