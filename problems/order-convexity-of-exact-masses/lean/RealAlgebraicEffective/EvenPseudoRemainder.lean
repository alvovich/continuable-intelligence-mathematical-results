import RealAlgebraicEffective.CoefficientData

/-! # Data-returning realization of the accepted even pseudo-division

This is the recursive construction in `Submission.Helpers.exists_even_pseudo_remainder`.
The recursion budget is derived from the exact dividend degree; the proof below shows that
it is sufficient. It is never an external cutoff or an assumption about generic parameters.
-/

namespace RealAlgebraicEffective.ExecutableSupport
open LeanEval.ProgramVerification.RealClosedFieldQE
open Submission.Helpers
open Polynomial

/-- The multiplier used by the existing leading-coefficient cancellation step. -/
noncomputable def cancellationMultiplier (p q : Term) : Term :=
  .mul (leadingTerm q) (termPower (.var 0) (termDegree q - termDegree p))

/-- The exact symbolic cancellation step, preserving every parameter branch. -/
noncomputable def cancellationDividend (p q : Term) : Term :=
  .add (.mul (leadingTerm p) q) (.neg (.mul (cancellationMultiplier p q) p))

theorem cancellationMultiplier_correct (p q : Term) :
    termPoly (cancellationMultiplier p q) =
      C (termPoly q).leadingCoeff * X ^ ((termPoly q).natDegree - (termPoly p).natDegree) := by
  simp only [cancellationMultiplier, termPoly, leadingTerm_correct,
    termPower_correct, termDegree_eq]

theorem cancellationDividend_correct (p q : Term) :
    termPoly (cancellationDividend p q) = C (termPoly p).leadingCoeff * termPoly q -
      termPoly (cancellationMultiplier p q) * termPoly p := by
  simp only [cancellationDividend, termPoly, leadingTerm_correct, sub_eq_add_neg]

/-- The degree decrease from the accepted pseudo-division proof, on the returned syntax. -/
theorem cancellation_degree_lt (p q : Term) (hp : 0 < termDegree p)
    (hq : termIsZero q ≠ true) (hdeg : termDegree p ≤ termDegree q) :
    termDegree (cancellationDividend p q) < termDegree q := by
  rw [termDegree_eq] at hp hdeg ⊢
  rw [termDegree_eq] at hdeg ⊢
  have hp0 : termPoly p ≠ 0 := ne_zero_of_natDegree_gt hp
  have hq0 : termPoly q ≠ 0 := (termIsZero_iff q).not.mp hq
  have hc : (termPoly p).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hqc : (termPoly q).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  let a := termPoly (cancellationMultiplier p q)
  let u := C (termPoly p).leadingCoeff * termPoly q
  let v := a * termPoly p
  have ha : a ≠ 0 := by
    dsimp [a]
    rw [cancellationMultiplier_correct]
    exact mul_ne_zero (C_ne_zero.mpr hqc) (pow_ne_zero _ X_ne_zero)
  have hu : u ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hq0
  have hv : v ≠ 0 := mul_ne_zero ha hp0
  have hnu : u.natDegree = (termPoly q).natDegree := by
    dsimp [u]
    rw [natDegree_mul (C_ne_zero.mpr hc) hq0, natDegree_C, zero_add]
  have hnv : v.natDegree = (termPoly q).natDegree := by
    dsimp [v]
    rw [natDegree_mul ha hp0]
    dsimp [a]
    rw [cancellationMultiplier_correct, natDegree_C_mul_X_pow _ _ hqc]
    omega
  have hdu : u.degree = (termPoly q).degree := by
    rw [degree_eq_natDegree hu, degree_eq_natDegree hq0, hnu]
  have hdv : v.degree = (termPoly q).degree := by
    rw [degree_eq_natDegree hv, degree_eq_natDegree hq0, hnv]
  have hlc : u.leadingCoeff = v.leadingCoeff := by
    dsimp [u, v, a]
    rw [cancellationMultiplier_correct, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_mul, leadingCoeff_C_mul_X_pow]
    exact mul_comm _ _
  have ht : (u - v).degree < (termPoly q).degree :=
    (degree_sub_lt_left (hdu.trans hdv.symm) hu hlc).trans_eq hdu
  rw [cancellationDividend_correct]
  change (u - v).natDegree < (termPoly q).natDegree
  by_cases hzero : u - v = 0
  · rw [hzero, natDegree_zero]
    exact hp.trans_le hdeg
  · rw [degree_eq_natDegree hzero, degree_eq_natDegree hq0] at ht
    exact WithBot.coe_lt_coe.mp ht

/-- Actual finite data, not an existential result selected from a proof. -/
structure EvenRemainder where
  exponent : ℕ
  quotient : Term
  remainder : Term

/-- Degree-bounded recursion implementing the already proved symbolic cancellation. -/
noncomputable def evenAux (p : Term) : ℕ → Term → EvenRemainder
  | 0, q => ⟨0, .const 0, q⟩
  | fuel + 1, q =>
    if termIsZero q = true then ⟨0, .const 0, .const 0⟩
    else if termDegree q < termDegree p then ⟨0, .const 0, q⟩
    else
      let a := cancellationMultiplier p q
      let w := evenAux p fuel (cancellationDividend p q)
      ⟨w.exponent + 1,
        .add (.mul (termPower (leadingTerm p) (2 * w.exponent + 1)) a)
          (.mul (leadingTerm p) w.quotient),
        .mul (leadingTerm p) w.remainder⟩

/-- The same symbolic specification as `exists_even_pseudo_remainder`. -/
def EvenRemainder.Correct (w : EvenRemainder) (p q : Term) : Prop :=
  C ((termPoly p).leadingCoeff ^ (2 * w.exponent)) * termPoly q =
    termPoly p * termPoly w.quotient + termPoly w.remainder ∧
  (termPoly w.remainder).natDegree < (termPoly p).natDegree

theorem evenAux_correct (p : Term) (hp : 0 < termDegree p) (fuel : ℕ) (q : Term)
    (hf : termDegree q < fuel) : (evenAux p fuel q).Correct p q := by
  induction fuel generalizing q with
  | zero => omega
  | succ fuel ih =>
    by_cases hz : termIsZero q = true
    · have hq := (termIsZero_iff q).mp hz
      simpa [evenAux, hz, EvenRemainder.Correct, termPoly, hq] using
        ((termDegree_eq p) ▸ hp)
    by_cases hl : termDegree q < termDegree p
    · have hlt : (termPoly q).natDegree < (termPoly p).natDegree := by
        simpa only [termDegree_eq] using hl
      simpa [evenAux, hz, hl, EvenRemainder.Correct, termPoly] using hlt
    have hnext := cancellation_degree_lt p q hp hz (Nat.le_of_not_gt hl)
    have hchild : termDegree (cancellationDividend p q) < fuel := by omega
    have hc := ih (cancellationDividend p q) hchild
    let w := evenAux p fuel (cancellationDividend p q)
    change w.Correct p (cancellationDividend p q) at hc
    obtain ⟨hid, hr⟩ := hc
    simp only [evenAux, hz, hl, if_false]
    change (EvenRemainder.mk (w.exponent + 1) _ _).Correct p q
    constructor
    · change C ((termPoly p).leadingCoeff ^ (2 * (w.exponent + 1))) * termPoly q = _
      simp only [termPoly, termPower_correct, leadingTerm_correct]
      rw [cancellationDividend_correct] at hid
      simp only [Nat.mul_add, Nat.mul_one, map_pow, map_mul, pow_add, pow_one,
        pow_two] at hid ⊢
      linear_combination C (termPoly p).leadingCoeff * hid
    · change (termPoly (.mul (leadingTerm p) w.remainder)).natDegree < _
      simp only [termPoly, leadingTerm_correct]
      have hle := natDegree_mul_le (p := C (termPoly p).leadingCoeff)
        (q := termPoly w.remainder)
      simp only [natDegree_C, zero_add] at hle
      exact hle.trans_lt hr

/-- Positive-degree divisors produce data. Degree-zero inputs are outside this owner's contract. -/
noncomputable def evenPseudoRemainder (p q : Term) : Option EvenRemainder :=
  if 0 < termDegree p then some (evenAux p (termDegree q + 1) q) else none

theorem evenPseudoRemainder_complete (p q : Term) (hp : 0 < (termPoly p).natDegree) :
    ∃ w, evenPseudoRemainder p q = some w ∧ w.Correct p q := by
  have h : 0 < termDegree p := by simpa only [termDegree_eq] using hp
  refine ⟨evenAux p (termDegree q + 1) q, by simp [evenPseudoRemainder, h], ?_⟩
  exact evenAux_correct p h _ q (Nat.lt_succ_self _)

theorem evenPseudoRemainder_correct (p q : Term) (w : EvenRemainder)
    (h : evenPseudoRemainder p q = some w) : w.Correct p q := by
  unfold evenPseudoRemainder at h
  split_ifs at h with hp
  · cases Option.some.inj h
    exact evenAux_correct p hp _ q (Nat.lt_succ_self _)

end RealAlgebraicEffective.ExecutableSupport
