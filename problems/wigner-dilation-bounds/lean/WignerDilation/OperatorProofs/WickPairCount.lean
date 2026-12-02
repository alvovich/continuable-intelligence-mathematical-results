import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Data.Nat.Factorial.DoubleFactorial

namespace WignerDilation.OperatorProofs

open Equiv Nat

/-- Fixed-point-free involutions, the pairings used in Wick's rule. -/
def IsWickPair {ι : Type*} (sigma : Perm ι) : Prop :=
  sigma ^ 2 = 1 ∧ ∀ x, sigma x ≠ x

theorem isWickPair_iff_cycleType {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (hcard : Fintype.card ι = 2 * p) (sigma : Perm ι) :
    IsWickPair sigma ↔ sigma.cycleType = Multiset.replicate p 2 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro ⟨hpow, hfixed⟩
    have hs : sigma.support = Finset.univ := by
      ext i
      simp [Perm.mem_support, hfixed]
    have hM := Perm.cycleType_of_pow_prime_eq_one hpow
    have hn : sigma.cycleType.card * 2 = 2 * p := by
      calc
        _ = (Multiset.replicate sigma.cycleType.card 2).sum := by
          simp [mul_comm]
        _ = _ := by rw [← hM, Perm.sum_cycleType, hs, Finset.card_univ, hcard]
    rw [hM, show sigma.cycleType.card = p by omega]
  · intro hM
    constructor
    · apply Perm.pow_prime_eq_one_iff.mpr
      intro c hc
      rw [hM] at hc
      exact Multiset.eq_of_mem_replicate hc
    · have hs : sigma.support.card = Fintype.card ι := by
        rw [← Perm.sum_cycleType, hM, Multiset.sum_replicate, hcard]
        simp [mul_comm]
      have hU : sigma.support = Finset.univ := sigma.support.eq_univ_of_card hs
      intro i
      exact Perm.mem_support.mp (by rw [hU]; exact Finset.mem_univ _)

theorem even_card_of_isWickPair {ι : Type*} [Fintype ι] {sigma : Perm ι}
    (h : IsWickPair sigma) : Even (Fintype.card ι) := by
  classical
  have hs : sigma.support = Finset.univ := by
    ext i
    simp [Perm.mem_support, h.2]
  have hn : 2 ∣ sigma.support.card := Perm.two_dvd_card_support h.1
  rwa [hs, Finset.card_univ, ← even_iff_two_dvd] at hn

theorem card_isWickPair_even {ι : Type*} [Fintype ι] {p : ℕ}
    (hcard : Fintype.card ι = 2 * p) :
    Nat.card {sigma : Perm ι // IsWickPair sigma} = (2 * p - 1)‼ := by
  classical
  have htype : Nat.card {sigma : Perm ι // IsWickPair sigma} =
      (Finset.univ.filter
        (fun sigma : Perm ι ↦ sigma.cycleType = Multiset.replicate p 2)).card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun sigma ↦ by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
        isWickPair_iff_cycleType hcard sigma)
  rw [htype, Perm.card_of_cycleType]
  cases p with
  | zero => simp [hcard]
  | succ p =>
    have hm : (Multiset.replicate (p + 1) 2).toFinset = {2} := by
      ext n
      rw [Multiset.mem_toFinset, Multiset.mem_replicate, Finset.mem_singleton]
      simp
    have hfact : (2 * (p + 1))! = (2 * (p + 1))‼ * (2 * (p + 1) - 1)‼ := by
      conv_lhs => rw [show 2 * (p + 1) = (2 * (p + 1) - 1) + 1 by omega]
      rw [Nat.factorial_eq_mul_doubleFactorial, show 2 * (p + 1) - 1 + 1 = 2 * (p + 1) by omega]
    have hsum : (Multiset.replicate (p + 1) 2).sum = 2 * (p + 1) := by
      simp [Multiset.sum_replicate, mul_comm, Nat.add_mul, add_comm]
    have hall : ∀ a ∈ Multiset.replicate (p + 1) 2, 2 ≤ a := by
      intro a ha
      exact (Multiset.eq_of_mem_replicate ha).ge
    rw [hcard, if_pos ⟨hsum.le, hall⟩, hsum]
    simp only [Nat.sub_self, Nat.factorial_zero, one_mul, Multiset.prod_replicate,
      hm, Finset.prod_singleton, Multiset.count_replicate_self]
    rw [hfact, Nat.doubleFactorial_two_mul, mul_comm (2 ^ (p + 1) * (p + 1)!)]
    exact Nat.mul_div_cancel _ (by positivity)

theorem card_isWickPair {ι : Type*} [Fintype ι] :
    Nat.card {sigma : Perm ι // IsWickPair sigma} =
      if Even (Fintype.card ι) then (Fintype.card ι - 1)‼ else 0 := by
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    rw [show Fintype.card ι = 2 * p by omega]
    exact card_isWickPair_even (by omega)
  · classical
    let : IsEmpty {sigma : Perm ι // IsWickPair sigma} :=
      ⟨fun sigma ↦ h (even_card_of_isWickPair sigma.2)⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]

end WignerDilation.OperatorProofs
