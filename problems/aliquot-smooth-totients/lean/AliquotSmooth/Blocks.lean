import AliquotSmooth.Arith

/-!
# Blocks of primes

The integers with few primes that divide them exactly once have small upper density. The two
counting lemmas at the beginning are copied from the Lean project of the note on an
inclusion-exclusion bound for systems of congruences.
-/

set_option autoImplicit false

open Finset

namespace AliquotSmooth

/-- Shifts by a period do not change the number of elements in a class. -/
theorem card_class_le {L m Q a j : ℕ} {p : ℕ → Prop} [DecidablePred p] (hL : 0 < L) (hm : m ∣ L)
    (hm1 : 1 < m) (hQ : m.Coprime Q) (hp : ∀ x y, x ≡ y [MOD Q] → p x → p y)
    (hpL : ∀ x y, x ≡ y [MOD L] → p x → p y) :
    #{x ∈ range L | x ≡ j [MOD m] ∧ p x} ≤ #{x ∈ range L | x ≡ a [MOD m] ∧ p x} := by
  obtain ⟨q, hq⟩ : ∃ q, Q * q ≡ 1 [MOD m] := by
    obtain ⟨q, -, hq⟩ := Nat.exists_mul_mod_eq_one_of_coprime hQ.symm hm1
    exact ⟨q, by rw [Nat.ModEq, hq, Nat.mod_eq_of_lt hm1]⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Q * (q * (a + (m - 1) * j)) := ⟨_, rfl⟩
  have hsQ : s ≡ 0 [MOD Q] := by
    rw [hs]
    exact (Nat.modEq_zero_iff_dvd).2 (dvd_mul_right _ _)
  have hsm : j + s ≡ a [MOD m] := by
    have h1 : s ≡ 1 * (a + (m - 1) * j) [MOD m] := by
      rw [hs, ← mul_assoc]
      exact hq.mul_right _
    have h2 : j + 1 * (a + (m - 1) * j) = a + m * j := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      ring
    have h3 := (Nat.ModEq.refl j).add h1
    rw [h2] at h3
    refine h3.trans ?_
    simp [Nat.ModEq]
  refine card_le_card_of_injOn (fun x => (x + s) % L) ?_ ?_
  · intro x hx
    have hx' : x ∈ {x ∈ range L | x ≡ j [MOD m] ∧ p x} := hx
    rw [mem_filter, mem_range] at hx'
    obtain ⟨-, h2, h3⟩ := hx'
    have e1 : (x + s) % L ≡ x + s [MOD L] := Nat.mod_modEq _ _
    have goal : (x + s) % L ∈ {x ∈ range L | x ≡ a [MOD m] ∧ p x} := by
      rw [mem_filter, mem_range]
      refine ⟨Nat.mod_lt _ hL, ?_, ?_⟩
      · exact (e1.of_dvd hm).trans ((h2.add_right s).trans hsm)
      · refine hpL _ _ e1.symm (hp x _ ?_ h3)
        exact ((Nat.ModEq.refl x).add hsQ).symm
    exact goal
  · intro x hx y hy hxy
    have hx' : x ∈ {x ∈ range L | x ≡ j [MOD m] ∧ p x} := hx
    have hy' : y ∈ {x ∈ range L | x ≡ j [MOD m] ∧ p x} := hy
    rw [mem_filter, mem_range] at hx' hy'
    have h1 : x + s ≡ y + s [MOD L] := hxy
    have h2 := h1.add_right_cancel'
    exact Nat.ModEq.eq_of_lt_of_lt h2 hx'.1 hy'.1

/-- A class and a periodic set with a coprime period are independent. -/
theorem card_class {L m Q a : ℕ} {p : ℕ → Prop} [DecidablePred p] (hL : 0 < L) (hm : m ∣ L)
    (hm1 : 1 < m) (hQ : m.Coprime Q) (hp : ∀ x y, x ≡ y [MOD Q] → p x → p y)
    (hpL : ∀ x y, x ≡ y [MOD L] → p x → p y) :
    m * #{x ∈ range L | x ≡ a [MOD m] ∧ p x} = #{x ∈ range L | p x} := by
  have hm0 : 0 < m := by omega
  have h1 : #{x ∈ range L | p x} =
      ∑ j ∈ range m, #{x ∈ {x ∈ range L | p x} | x % m = j} :=
    card_eq_sum_card_fiberwise fun x _ => mem_coe.2 (mem_range.2 (Nat.mod_lt _ hm0))
  have h2 : ∀ j ∈ range m, #{x ∈ {x ∈ range L | p x} | x % m = j} =
      #{x ∈ range L | x ≡ a [MOD m] ∧ p x} := by
    intro j hj
    have e : {x ∈ {x ∈ range L | p x} | x % m = j} = {x ∈ range L | x ≡ j [MOD m] ∧ p x} := by
      rw [filter_filter]
      refine filter_congr fun x _ => ?_
      rw [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.1 hj), and_comm]
    rw [e]
    exact le_antisymm (card_class_le hL hm hm1 hQ hp hpL) (card_class_le hL hm hm1 hQ hp hpL)
  rw [h1, sum_congr rfl h2, sum_const, card_range, smul_eq_mul]

/-- Divisibility by exactly the first power of `p`, through the residue modulo `p ^ 2`. -/
theorem simple_iff {p x : ℕ} (hp : p.Prime) :
    (p ∣ x ∧ ¬ p ^ 2 ∣ x) ↔ ∃ u ∈ Icc 1 (p - 1), x ≡ p * u [MOD p ^ 2] := by
  have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
  have hpd : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  have e1 : p ∣ x ↔ p ∣ x % p ^ 2 := by
    constructor
    · intro h
      exact (Nat.dvd_mod_iff hpd).2 h
    · intro h
      exact (Nat.dvd_mod_iff hpd).1 h
  have e2 : p ^ 2 ∣ x ↔ x % p ^ 2 = 0 := Nat.dvd_iff_mod_eq_zero
  rw [e1, e2]
  constructor
  · rintro ⟨⟨u, hu⟩, h0⟩
    have hlt := Nat.mod_lt x hp2
    refine ⟨u, mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos u with rfl | h
      · rw [mul_zero] at hu
        exact absurd hu h0
      · exact h
    · have : p * u < p * p := by rw [← hu, ← sq]; exact hlt
      have := Nat.lt_of_mul_lt_mul_left this
      omega
    · rw [Nat.ModEq, ← hu, Nat.mod_eq_of_lt hlt]
  · rintro ⟨u, hu, hx⟩
    obtain ⟨h1, h2⟩ := mem_Icc.1 hu
    have hlt : p * u < p ^ 2 := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_left (by have := hp.two_le; omega) hp.pos
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at hx
    rw [hx]
    exact ⟨dvd_mul_right p u, Nat.mul_ne_zero hp.ne_zero (by omega)⟩

/-- Removing the integers that are divisible exactly once by `p` multiplies a count by
`1 - (p - 1) / p ^ 2`. -/
theorem card_not_simple {L p Q : ℕ} {P : ℕ → Prop} [DecidablePred P] (hp : p.Prime) (hL : 0 < L)
    (hpL : p ^ 2 ∣ L) (hQ : (p ^ 2).Coprime Q) (hPQ : ∀ x y, x ≡ y [MOD Q] → P x → P y)
    (hPL : ∀ x y, x ≡ y [MOD L] → P x → P y) :
    #{x ∈ range L | ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x) ∧ P x} * p ^ 2 =
      #{x ∈ range L | P x} * (p ^ 2 - (p - 1)) := by
  have hm1 : 1 < p ^ 2 := by
    have := hp.two_le
    nlinarith
  have hsplit := card_filter_add_card_filter_not (s := {x ∈ range L | P x})
    (fun x : ℕ => p ∣ x ∧ ¬ p ^ 2 ∣ x)
  rw [filter_filter, filter_filter] at hsplit
  have hsimple : #{x ∈ range L | P x ∧ (p ∣ x ∧ ¬ p ^ 2 ∣ x)} * p ^ 2 =
      (p - 1) * #{x ∈ range L | P x} := by
    have e : {x ∈ range L | P x ∧ (p ∣ x ∧ ¬ p ^ 2 ∣ x)} =
        (Icc 1 (p - 1)).biUnion fun u => {x ∈ range L | x ≡ p * u [MOD p ^ 2] ∧ P x} := by
      ext x
      simp only [mem_filter, mem_biUnion, simple_iff hp]
      constructor
      · rintro ⟨hx, hP, u, hu, hxu⟩
        exact ⟨u, hu, hx, hxu, hP⟩
      · rintro ⟨u, hu, hx, hxu, hP⟩
        exact ⟨hx, hP, u, hu, hxu⟩
    rw [e, card_biUnion, sum_mul]
    · have h1 : ∀ u ∈ Icc 1 (p - 1), #{x ∈ range L | x ≡ p * u [MOD p ^ 2] ∧ P x} * p ^ 2 =
          #{x ∈ range L | P x} := fun u _ => by
        rw [mul_comm]
        exact card_class hL hpL hm1 hQ hPQ hPL
      rw [sum_congr rfl h1, sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
    · intro u hu v hv huv
      rw [Function.onFun, disjoint_left]
      intro x hx hy
      obtain ⟨-, hxu, -⟩ := mem_filter.1 hx
      obtain ⟨-, hxv, -⟩ := mem_filter.1 hy
      have h2 := hxu.symm.trans hxv
      have hu' := mem_Icc.1 hu
      have hv' := mem_Icc.1 hv
      have hlt : ∀ w, w ≤ p - 1 → p * w < p ^ 2 := fun w hw => by
        rw [sq]
        exact Nat.mul_lt_mul_of_pos_left (by have := hp.two_le; omega) hp.pos
      rw [Nat.ModEq, Nat.mod_eq_of_lt (hlt u hu'.2), Nat.mod_eq_of_lt (hlt v hv'.2)] at h2
      exact huv (Nat.eq_of_mul_eq_mul_left hp.pos h2)
  have hle : p - 1 ≤ p ^ 2 := (Nat.sub_le p 1).trans (Nat.le_self_pow two_ne_zero p)
  have h3 : #{x ∈ range L | P x ∧ ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)} =
      #{x ∈ range L | ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x) ∧ P x} := by
    congr 1
    exact filter_congr fun x _ => and_comm
  rw [← h3]
  have hA : #{x ∈ range L | P x ∧ ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)} =
      #{x ∈ range L | P x} - #{x ∈ range L | P x ∧ (p ∣ x ∧ ¬ p ^ 2 ∣ x)} := by omega
  rw [hA, Nat.sub_mul, hsimple, Nat.mul_sub, mul_comm (#{x ∈ range L | P x}) (p - 1)]

/-- The integers below `L` with no prime of `B` dividing them exactly once. -/
theorem card_no_simple (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) {L : ℕ} (hL : 0 < L)
    (hBL : ∏ p ∈ B, p ^ 2 ∣ L) :
    #{x ∈ range L | ∀ p ∈ B, ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)} * ∏ p ∈ B, p ^ 2 =
      L * ∏ p ∈ B, (p ^ 2 - (p - 1)) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    have hBa : ∀ p ∈ B, p.Prime := fun p hp => hB p (mem_insert_of_mem hp)
    have hap := hB a (mem_insert_self _ _)
    rw [prod_insert ha] at hBL ⊢
    rw [prod_insert ha]
    have hcop : (a ^ 2).Coprime (∏ p ∈ B, p ^ 2) := by
      refine Nat.Coprime.prod_right fun p hp => Nat.Coprime.pow _ _ ?_
      exact (Nat.coprime_primes hap (hBa p hp)).2 fun h => ha (h ▸ hp)
    have hP : ∀ x y, x ≡ y [MOD ∏ p ∈ B, p ^ 2] → (∀ p ∈ B, ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)) →
        ∀ p ∈ B, ¬ (p ∣ y ∧ ¬ p ^ 2 ∣ y) := by
      intro x y hxy hx p hp hy
      have hm : x ≡ y [MOD p ^ 2] := hxy.of_dvd (dvd_prod_of_mem (fun q : ℕ => q ^ 2) hp)
      refine hx p hp ?_
      rw [simple_iff (hBa p hp)] at hy ⊢
      obtain ⟨u, hu, hyu⟩ := hy
      exact ⟨u, hu, hm.trans hyu⟩
    have hPL : ∀ x y, x ≡ y [MOD L] → (∀ p ∈ B, ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)) →
        ∀ p ∈ B, ¬ (p ∣ y ∧ ¬ p ^ 2 ∣ y) := fun x y hxy =>
      hP x y (hxy.of_dvd (dvd_trans (dvd_mul_left _ _) hBL))
    have key := card_not_simple hap hL (dvd_trans (dvd_mul_right _ _) hBL) hcop hP hPL
    have ih' := ih hBa (dvd_trans (dvd_mul_left _ _) hBL)
    have e : {x ∈ range L | ∀ p ∈ insert a B, ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)} =
        {x ∈ range L | ¬ (a ∣ x ∧ ¬ a ^ 2 ∣ x) ∧ ∀ p ∈ B, ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)} := by
      refine filter_congr fun x _ => ?_
      rw [forall_mem_insert]
    rw [e]
    calc #{x ∈ range L | ¬ (a ∣ x ∧ ¬ a ^ 2 ∣ x) ∧ ∀ p ∈ B, ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)} *
          (a ^ 2 * ∏ p ∈ B, p ^ 2)
        = #{x ∈ range L | ¬ (a ∣ x ∧ ¬ a ^ 2 ∣ x) ∧ ∀ p ∈ B, ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)} * a ^ 2 *
          ∏ p ∈ B, p ^ 2 := by ring
      _ = #{x ∈ range L | ∀ p ∈ B, ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)} * (a ^ 2 - (a - 1)) *
          ∏ p ∈ B, p ^ 2 := by rw [key]
      _ = L * ((a ^ 2 - (a - 1)) * ∏ p ∈ B, (p ^ 2 - (p - 1))) := by
          rw [mul_right_comm, ih']
          ring

end AliquotSmooth
