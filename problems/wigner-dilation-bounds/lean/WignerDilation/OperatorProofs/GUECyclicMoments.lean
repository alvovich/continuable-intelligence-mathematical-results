import WignerDilation.OperatorProofs.GUECyclicTerms

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv MeasureTheory ProbabilityTheory

open Classical in
/-- Summing labels constant on a permutation's cycles gives its exact Wick multiplicity. -/
theorem sum_const_rotation_indices {D : Type*} [Fintype D] [DecidableEq D]
    (f : Perm D) (N : ℕ) (z : ℂ) :
    (∑ v : D → Fin N, if ∀ e, v (f e) = v e then z else 0) =
      (N : ℂ) ^ Nat.card (Quotient (Perm.SameCycle.setoid f)) * z := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard :
      (Finset.univ.filter (fun v : D → Fin N ↦ ∀ e, v (f e) = v e)).card =
        N ^ Nat.card (Quotient (Perm.SameCycle.setoid f)) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_orbitAssignments f N
  rw [hcard, Nat.cast_pow]

set_option maxHeartbeats 2000000 in
-- The nested dependent finite sums require extra elaboration of their Fintype instances.
open Classical in
/-- Sum a finite family of cyclic GUE words over every original matrix index. -/
theorem gue_cyclic_moment {Ω D C : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Fintype D] [DecidableEq D] [Fintype C] {d N p : ℕ}
    (hD : Fintype.card D = 2 * p)
    (gamma : Perm D) (g : (Fin d × (Fin N × Fin N)) → Ω → ℝ)
    (hI : iIndepFun g μ) (hg : ∀ s, HasLaw (g s) (gaussianReal 0 1) μ)
    (color : C → D → Fin d) :
    (∫ ω, ∑ c : C, ∑ v : D → Fin N, ∏ e,
      gueMatrix (fun s ↦ g (color c e,s) ω) (v e) (v (gamma e)) ∂μ) =
      ∑ a : {a : Perm D // IsWickPair a}, ∑ c : C,
        if ∀ e, color c (a.1 e) = color c e then
          (N : ℂ) ^ Nat.card (Quotient (Perm.SameCycle.setoid (gamma * a.1))) *
            ((N : ℂ)⁻¹) ^ p
        else 0 := by
  classical
  let entryWord (c : C) (v : D → Fin N) (ω : Ω) : ℂ :=
    ∏ e, gueMatrix (fun s ↦ g (color c e,s) ω) (v e) (v (gamma e))
  have hint (c : C) (v : D → Fin N) : Integrable (entryWord c v) μ :=
    integrable_gue_entry_product g hg (color c) v (fun e ↦ v (gamma e))
  change (∫ ω, ∑ c : C, ∑ v : D → Fin N, entryWord c v ω ∂μ) = _
  rw [integral_finsetSum _ (fun c _ ↦ integrable_finsetSum _ (fun v _ ↦ hint c v))]
  simp_rw [integral_finsetSum _ (fun v _ ↦ hint _ v)]
  have hterm (c : C) (v : D → Fin N) :
      (∫ ω, entryWord c v ω ∂μ) =
        ∑ a : {a : Perm D // IsWickPair a},
          if (∀ x, color c (a.1 x) = color c x) ∧ ∀ x, v ((gamma * a.1) x) = v x then
            ((N : ℂ)⁻¹) ^ p else 0 := by
    have hw := integral_gue_cyclic_word (gamma := gamma) hD g hI hg (color c) v
    convert hw using 2
    ext x
    simp only [Finset.mem_univ]
  simp_rw [hterm]
  let t (c : C) (v : D → Fin N) (a : {a : Perm D // IsWickPair a}) : ℂ :=
    if (∀ x, color c (a.1 x) = color c x) ∧ ∀ x, v ((gamma * a.1) x) = v x then
      ((N : ℂ)⁻¹) ^ p else 0
  change (∑ c : C, ∑ v : D → Fin N, ∑ a : {a : Perm D // IsWickPair a}, t c v a) = _
  have hswap (c : C) :
      (∑ v : D → Fin N, ∑ a : {a : Perm D // IsWickPair a}, t c v a) =
        ∑ a : {a : Perm D // IsWickPair a}, ∑ v : D → Fin N, t c v a := Finset.sum_comm
  simp_rw [hswap]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  unfold t
  by_cases hcol : ∀ e, color c (a.1 e) = color c e
  · simpa [hcol] using sum_const_rotation_indices (gamma * a.1) N (((N : ℂ)⁻¹) ^ p)
  · simp [hcol]

end WignerDilation.OperatorProofs
