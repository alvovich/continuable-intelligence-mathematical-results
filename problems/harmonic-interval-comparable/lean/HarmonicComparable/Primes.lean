import Mathlib

set_option autoImplicit false

/-!
# Prime supply (Lemma 6) and a Chebyshev upper bound

`four_pow_le_bertrand`: Erdős's inequality from his proof of Bertrand's postulate, with the primes
of `(n, 2n]` kept: `4^n ≤ (2n)^(√(2n) + 1 + #P) * 4^(2n/3)`, `P` the primes of `(n, 2n]`. The bound
of the factors at most `2n/3` is the one of mathlib's `Nat.centralBinom_le_of_no_bertrand_prime`
(file `Mathlib/NumberTheory/Bertrand.lean`), whose proof is adapted here.

`card_primes_density`: with `2n < 2^L`, `2n ≤ L (√(2n) + 1 + #P) + 2 ⌊2n/3⌋`.

`exists_spread_primes`: if `(⌊n/W⌋ + 1) j G < #P`, there are `j + 1` primes in `(n, 2n]` with
pairwise gaps at least `G` and all within `W` of each other (pigeonhole over blocks of length `W`,
then a greedy choice inside one block).

`pow_card_big_le`, `primeCounting_le_quarter`, `pow_primeCounting_le`: the primes of `(√x, x]`
satisfy `x^# ≤ 16^x`; hence `π x ≤ x/4` for `x ≥ 2^32` and `x^(π x) ≤ x^(√x) 16^x`.
-/

namespace HarmonicComparable

open Finset Nat

/-- The primes of `(n, 2n]`. -/
def bertrandPrimes (n : ℕ) : Finset ℕ := (Ioc n (2 * n)).filter Nat.Prime

/-- The factors of `centralBinom n` at primes at most `2n/3` (adapted from mathlib's
`Nat.centralBinom_le_of_no_bertrand_prime`). -/
theorem prod_small_le (n : ℕ) (hn : 2 < n) :
    ∏ p ∈ range (2 * n / 3 + 1), p ^ (centralBinom n).factorization p
      ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt hn
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
    rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
  rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
  apply mul_le_mul'
  · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
    have : (Finset.Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by
      rw [card_Icc, Nat.add_sub_cancel]
    rw [Finset.prod_const]
    refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
    refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
    exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le

/-- The factors of `centralBinom n` at the numbers of `(2n/3, 2n]` multiply to at most
`(2n)^#P`, `P` the primes of `(n, 2n]`. -/
theorem prod_large_le (n : ℕ) (hn : 2 < n) :
    ∏ p ∈ Ico (2 * n / 3 + 1) (2 * n + 1), p ^ (centralBinom n).factorization p
      ≤ (2 * n) ^ (bertrandPrimes n).card := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt hn
  have hsub : ∏ p ∈ Ico (2 * n / 3 + 1) (2 * n + 1), p ^ (centralBinom n).factorization p
      = ∏ p ∈ bertrandPrimes n, p ^ (centralBinom n).factorization p := by
    symm
    refine Finset.prod_subset (fun p hp => ?_) (fun p hp hnot => ?_)
    · obtain ⟨h1, -⟩ := Finset.mem_filter.1 hp
      obtain ⟨h2, h3⟩ := Finset.mem_Ioc.1 h1
      exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hp
      by_cases hpr : p.Prime
      · have hle : p ≤ n := by
          by_contra hgt
          exact hnot (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, by omega⟩, hpr⟩)
        rw [factorization_centralBinom_of_two_mul_self_lt_three_mul hn hle (by omega),
          _root_.pow_zero]
      · rw [factorization_eq_zero_of_not_prime _ hpr, _root_.pow_zero]
  rw [hsub, ← Finset.prod_const]
  exact Finset.prod_le_prod' fun p _ => pow_factorization_choose_le (mul_pos two_pos n_pos)

/-- **Erdős's inequality with the primes of `(n, 2n]` kept.** -/
theorem four_pow_le_bertrand (n : ℕ) (hn : 2 < n) :
    4 ^ n ≤ (2 * n) ^ (sqrt (2 * n) + 1 + (bertrandPrimes n).card) * 4 ^ (2 * n / 3) := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt hn
  have h1 := four_pow_le_two_mul_self_mul_centralBinom n n_pos
  rw [← prod_pow_factorization_centralBinom n,
    ← Finset.prod_range_mul_prod_Ico _ (by omega : 2 * n / 3 + 1 ≤ 2 * n + 1)] at h1
  refine h1.trans ?_
  calc 2 * n * ((∏ p ∈ range (2 * n / 3 + 1), p ^ (centralBinom n).factorization p)
        * ∏ p ∈ Ico (2 * n / 3 + 1) (2 * n + 1), p ^ (centralBinom n).factorization p)
      ≤ 2 * n * (((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3)) * (2 * n) ^ (bertrandPrimes n).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (prod_small_le n hn) (prod_large_le n hn))
    _ = (2 * n) ^ (sqrt (2 * n) + 1 + (bertrandPrimes n).card) * 4 ^ (2 * n / 3) := by ring

/-- **Density of the primes of `(n, 2n]`.** If `2n < 2^L`, then
`2n ≤ L (√(2n) + 1 + #P) + 2 ⌊2n/3⌋`. -/
theorem card_primes_density (n L : ℕ) (hn : 2 < n) (hL : 2 * n < 2 ^ L) :
    2 * n ≤ L * (sqrt (2 * n) + 1 + (bertrandPrimes n).card) + 2 * (2 * n / 3) := by
  have h := four_pow_le_bertrand n hn
  set E := sqrt (2 * n) + 1 + (bertrandPrimes n).card
  have h2 : (2 * n) ^ E ≤ (2 ^ L) ^ E := Nat.pow_le_pow_left hL.le E
  have h3 : (4 : ℕ) ^ n ≤ 2 ^ (L * E + 2 * (2 * n / 3)) := by
    calc (4 : ℕ) ^ n ≤ (2 * n) ^ E * 4 ^ (2 * n / 3) := h
      _ ≤ (2 ^ L) ^ E * 4 ^ (2 * n / 3) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (L * E + 2 * (2 * n / 3)) := by
        rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul] at h3
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h3
  omega

/-- **Pigeonhole over blocks.** A set of more than `(⌊n/W⌋ + 1) m` numbers of `(n, 2n]` has a
subset of more than `m` numbers lying within `W` of each other. -/
theorem exists_block (n W m : ℕ) (hW : 1 ≤ W) (P : Finset ℕ) (hP : P ⊆ Ioc n (2 * n))
    (hcount : (n / W + 1) * m < P.card) :
    ∃ Q ⊆ P, m < Q.card ∧ ∀ x ∈ Q, ∀ y ∈ Q, y < x + W := by
  have hmaps : ∀ p ∈ P, (p - n - 1) / W ∈ range (n / W + 1) := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 (hP hp)
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (by omega)
  rw [← Finset.card_range (n / W + 1)] at hcount
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcount
  refine ⟨{x ∈ P | (x - n - 1) / W = y}, Finset.filter_subset _ _, hy, ?_⟩
  intro a ha b hb
  obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
  obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
  obtain ⟨ha3, -⟩ := Finset.mem_Ioc.1 (hP ha1)
  obtain ⟨hb3, -⟩ := Finset.mem_Ioc.1 (hP hb1)
  have ea := Nat.div_add_mod (a - n - 1) W
  have eb := Nat.div_add_mod (b - n - 1) W
  have ma := Nat.mod_lt (a - n - 1) (by omega : 0 < W)
  have mb := Nat.mod_lt (b - n - 1) (by omega : 0 < W)
  rw [ha2] at ea
  rw [hb2] at eb
  generalize W * y = q at ea eb
  omega

/-- **Greedy choice.** A set of more than `j G` numbers has `j + 1` elements with pairwise gaps at
least `G`. -/
theorem exists_spread (G : ℕ) (hG : 1 ≤ G) :
    ∀ (j : ℕ) (Q : Finset ℕ), j * G < Q.card →
      ∃ S ⊆ Q, S.card = j + 1 ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → x + G ≤ y := by
  intro j
  induction j with
  | zero =>
    intro Q hQ
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [zero_mul] at hQ; exact hQ)
    refine ⟨{a}, Finset.singleton_subset_iff.2 ha, Finset.card_singleton a, ?_⟩
    intro x hx y hy hxy
    rw [Finset.mem_singleton] at hx hy
    omega
  | succ j ih =>
    intro Q hQ
    have hne : Q.Nonempty := Finset.card_pos.1 (by nlinarith)
    set m := Q.min' hne with hm
    set Q' := Q.filter (fun x => m + G ≤ x) with hQ'
    have hcov : Q ⊆ Q' ∪ Ico m (m + G) := by
      intro x hx
      have hmx : m ≤ x := Q.min'_le x hx
      by_cases h : m + G ≤ x
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨hmx, by omega⟩)
    have hc : Q.card ≤ Q'.card + G := by
      have := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      rwa [Nat.card_Ico, Nat.add_sub_cancel_left] at this
    have hQ'c : j * G < Q'.card := by
      have : (j + 1) * G = j * G + G := by ring
      omega
    obtain ⟨S', hS'Q', hS'c, hS'g⟩ := ih Q' hQ'c
    have hmS' : m ∉ S' := by
      intro h
      have := (Finset.mem_filter.1 (hS'Q' h)).2
      omega
    refine ⟨insert m S', ?_, by rw [Finset.card_insert_of_notMem hmS', hS'c], ?_⟩
    · exact Finset.insert_subset (Q.min'_mem hne)
        (hS'Q'.trans (Finset.filter_subset _ _))
    · intro x hx y hy hxy
      have hge : ∀ z ∈ S', m + G ≤ z := fun z hz => (Finset.mem_filter.1 (hS'Q' hz)).2
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · rcases Finset.mem_insert.1 hy with rfl | hy'
        · omega
        · exact hge y hy'
      · rcases Finset.mem_insert.1 hy with rfl | hy'
        · have := hge x hx'
          omega
        · exact hS'g x hx' y hy' hxy

/-- **Prime supply.** If `(⌊n/W⌋ + 1) j G` is less than the number of primes of `(n, 2n]`, there
are `j + 1` primes of `(n, 2n]` with pairwise gaps at least `G`, all within `W` of each other. -/
theorem exists_spread_primes (n W G j : ℕ) (hW : 1 ≤ W) (hG : 1 ≤ G)
    (hcount : (n / W + 1) * (j * G) < (bertrandPrimes n).card) :
    ∃ S : Finset ℕ, S.card = j + 1 ∧ (∀ x ∈ S, x.Prime ∧ n < x ∧ x ≤ 2 * n) ∧
      (∀ x ∈ S, ∀ y ∈ S, x < y → x + G ≤ y) ∧ (∀ x ∈ S, ∀ y ∈ S, y ≤ x + W) := by
  obtain ⟨Q, hQP, hQc, hQW⟩ := exists_block n W (j * G) hW (bertrandPrimes n)
    (Finset.filter_subset _ _) hcount
  obtain ⟨S, hSQ, hSc, hSg⟩ := exists_spread G hG j Q hQc
  refine ⟨S, hSc, fun x hx => ?_, hSg, fun x hx y hy => (hQW x (hSQ hx) y (hSQ hy)).le⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (hQP (hSQ hx))
  obtain ⟨h3, h4⟩ := Finset.mem_Ioc.1 h1
  exact ⟨h2, h3, h4⟩

/-- The primes of `(√x, x]`. -/
def bigPrimes (x : ℕ) : Finset ℕ := (primesLE x).filter (fun p => sqrt x < p)

/-- `x^#(primes of (√x, x]) ≤ 16^x`: each such prime has `x < p^2`, and their product is at most
the primorial, at most `4^x`. -/
theorem pow_card_big_le (x : ℕ) : x ^ (bigPrimes x).card ≤ 16 ^ x := by
  have h1 : x ^ (bigPrimes x).card ≤ (∏ p ∈ bigPrimes x, p) ^ 2 := by
    rw [← Finset.prod_const, ← Finset.prod_pow]
    refine Finset.prod_le_prod' fun p hp => ?_
    exact (Nat.sqrt_lt'.1 (Finset.mem_filter.1 hp).2).le
  have h2 : ∏ p ∈ bigPrimes x, p ≤ primorial x := by
    refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
    intro p hp _
    exact (Nat.prime_of_mem_primesLE hp).one_lt.le
  calc x ^ (bigPrimes x).card ≤ (∏ p ∈ bigPrimes x, p) ^ 2 := h1
    _ ≤ (4 ^ x) ^ 2 := Nat.pow_le_pow_left (h2.trans (primorial_le_four_pow x)) 2
    _ = 16 ^ x := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem card_small_le (x : ℕ) :
    ((primesLE x).filter (fun p => ¬ sqrt x < p)).card ≤ sqrt x := by
  have : (primesLE x).filter (fun p => ¬ sqrt x < p) ⊆ Icc 1 (sqrt x) := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_Icc.2 ⟨(Nat.prime_of_mem_primesLE h1).one_lt.le, not_lt.1 h2⟩
  have h := Finset.card_le_card this
  rwa [Nat.card_Icc, Nat.add_sub_cancel] at h

theorem primeCounting_eq_small_add_big (x : ℕ) :
    Nat.primeCounting x
      = ((primesLE x).filter (fun p => ¬ sqrt x < p)).card + (bigPrimes x).card := by
  rw [← primesLE_card_eq_primeCounting, bigPrimes, add_comm]
  exact (Finset.card_filter_add_card_filter_not _).symm

/-- `x^(Nat.primeCounting x) ≤ x^(√x) * 16^x` for `x ≥ 1`. -/
theorem pow_primeCounting_le (x : ℕ) (hx : 1 ≤ x) :
    x ^ Nat.primeCounting x ≤ x ^ sqrt x * 16 ^ x := by
  rw [primeCounting_eq_small_add_big x, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hx (card_small_le x)) (pow_card_big_le x)

/-- **Chebyshev's upper bound, crude form.** `Nat.primeCounting x ≤ x / 4` for `x ≥ 2^32`. -/
theorem primeCounting_le_quarter (x : ℕ) (hx : 2 ^ 32 ≤ x) : Nat.primeCounting x ≤ x / 4 := by
  have hbig : 32 * (bigPrimes x).card ≤ 4 * x := by
    have h1 : (2 ^ 32) ^ (bigPrimes x).card ≤ x ^ (bigPrimes x).card :=
      Nat.pow_le_pow_left hx _
    have h2 := (h1.trans (pow_card_big_le x))
    rw [← pow_mul, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul] at h2
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h2
  have hs8 : 8 ≤ sqrt x := by
    rw [Nat.le_sqrt]
    omega
  have hsx : sqrt x * sqrt x ≤ x := Nat.sqrt_le x
  have hsmall : 8 * sqrt x ≤ x := le_trans (Nat.mul_le_mul_right _ hs8) hsx
  have := card_small_le x
  rw [primeCounting_eq_small_add_big x]
  omega

end HarmonicComparable
