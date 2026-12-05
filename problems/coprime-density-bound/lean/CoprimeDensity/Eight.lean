import CoprimeDensity.Count
import CoprimeDensity.Small

/-!
# Eight primes

A system with the prime divisors `2, 3, 5, 7, 11, 13, 17, 19` for which the bound fails.
-/

set_option autoImplicit false

open Finset

namespace CoprimeDensity

/-- There are no three pairwise coprime elements if every element is divisible by `d` or `e`. -/
theorem triples_eq_zero {F : Finset ℕ} {d e : ℕ} (hd : 1 < d) (he : 1 < e)
    (h : ∀ m ∈ F, d ∣ m ∨ e ∣ m) : coprimeSum F 3 = 0 := by
  unfold coprimeSum
  rw [filter_eq_empty_iff.2, sum_empty]
  intro s hs hcop
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 hs
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 hcard
  have hx := h _ (hsub (show x ∈ ({x, y, z} : Finset ℕ) by simp))
  have hy := h _ (hsub (show y ∈ ({x, y, z} : Finset ℕ) by simp))
  have hz := h _ (hsub (show z ∈ ({x, y, z} : Finset ℕ) by simp))
  have cxy : Nat.Coprime x y := hcop _ (by simp) _ (by simp) hxy
  have cxz : Nat.Coprime x z := hcop _ (by simp) _ (by simp) hxz
  have cyz : Nat.Coprime y z := hcop _ (by simp) _ (by simp) hyz
  have key : ∀ {c a b : ℕ}, 1 < c → c ∣ a → c ∣ b → ¬ Nat.Coprime a b := fun hc ha hb =>
    Nat.not_coprime_of_dvd_of_dvd hc ha hb
  rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;> rcases hz with h3 | h3
  · exact key hd h1 h2 cxy
  · exact key hd h1 h2 cxy
  · exact key hd h1 h3 cxz
  · exact key he h2 h3 cyz
  · exact key hd h2 h3 cyz
  · exact key he h1 h3 cxz
  · exact key he h1 h2 cxy
  · exact key he h1 h2 cxy

/-- The sum of the reciprocals of the divisors. -/
def recipSum (n : ℕ) : ℚ := ∑ d ∈ n.divisors, (1 / d : ℚ)

theorem recipSum_eq {n : ℕ} (hn : 0 < n) : recipSum n = (∑ d ∈ n.divisors, d : ℕ) / (n : ℚ) := by
  unfold recipSum
  rw [← Nat.sum_div_divisors n fun d => (1 / d : ℚ)]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hdvd := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℚ) ≠ 0 := by
    have := Nat.pos_of_mem_divisors hd
    positivity
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  rw [Nat.cast_div hdvd hd0]
  field_simp

theorem recipSum_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) :
    recipSum (m * n) = recipSum m * recipSum n := by
  rw [recipSum_eq hm, recipSum_eq hn, recipSum_eq (Nat.mul_pos hm hn), h.sum_divisors_mul]
  push_cast
  rw [div_mul_div_comm]

theorem recipSum_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    recipSum (p ^ k) = ∑ i ∈ range (k + 1), (1 / (p : ℚ) ^ i) := by
  unfold recipSum
  rw [Nat.sum_divisors_prime_pow hp]
  push_cast
  rfl

/-- The part of the moduli without the primes three and five. -/
@[irreducible] def coreNumber : ℕ := 7 ^ 3 * (11 ^ 2 * (13 ^ 2 * 17 ^ 2))

/-- The odd moduli. -/
def oddModuli : Finset ℕ := (3 ^ 6 * (5 ^ 4 * coreNumber)).divisors \ coreNumber.divisors

/-- The even moduli. -/
def evenModuli : Finset ℕ := (2 ^ 12 * 19).divisors \ (19 : ℕ).divisors

theorem recipSum_core : recipSum coreNumber =
    400 / 343 * (133 / 121 * (183 / 169 * (307 / 289))) := by
  unfold coreNumber
  rw [recipSum_mul (by norm_num) (by norm_num) (by norm_num),
    recipSum_mul (by norm_num) (by norm_num) (by norm_num),
    recipSum_mul (by norm_num) (by norm_num) (by norm_num),
    recipSum_pow (by norm_num), recipSum_pow (by norm_num), recipSum_pow (by norm_num),
    recipSum_pow (by norm_num)]
  norm_num [sum_range_succ]

theorem core_pos : 0 < coreNumber := by norm_num [coreNumber]

theorem sum_odd : ∑ m ∈ oddModuli, (1 / m : ℚ) =
    (1093 / 729 * (781 / 625) - 1) * (400 / 343 * (133 / 121 * (183 / 169 * (307 / 289)))) := by
  have hsub : coreNumber.divisors ⊆ (3 ^ 6 * (5 ^ 4 * coreNumber)).divisors :=
    Nat.divisors_subset_of_dvd (by have := core_pos; positivity)
      (Dvd.intro_left (3 ^ 6 * 5 ^ 4) (by ring))
  have h1 := sum_sdiff (f := fun m : ℕ => (1 / m : ℚ)) hsub
  have h2 : recipSum (3 ^ 6 * (5 ^ 4 * coreNumber)) =
      1093 / 729 * (781 / 625 * recipSum coreNumber) := by
    rw [recipSum_mul (by norm_num) (by have := core_pos; positivity) (by norm_num [coreNumber]),
      recipSum_mul (by norm_num) core_pos (by norm_num [coreNumber]),
      recipSum_pow (by norm_num), recipSum_pow (by norm_num)]
    norm_num [sum_range_succ]
  have h3 := recipSum_core
  unfold recipSum at h2 h3
  rw [h3] at h1 h2
  rw [h2] at h1
  unfold oddModuli
  linarith

theorem sum_even_moduli : ∑ m ∈ evenModuli, (1 / m : ℚ) = 4095 / 4096 * (20 / 19) := by
  have hsub : (19 : ℕ).divisors ⊆ (2 ^ 12 * 19).divisors :=
    Nat.divisors_subset_of_dvd (by norm_num) (Dvd.intro_left (2 ^ 12) rfl)
  have h1 := sum_sdiff (f := fun m : ℕ => (1 / m : ℚ)) hsub
  have h3 : recipSum 19 = 20 / 19 := by
    have := recipSum_pow (p := 19) (by norm_num) 1
    rw [pow_one] at this
    rw [this]
    norm_num [sum_range_succ]
  have h2 : recipSum (2 ^ 12 * 19) = 8191 / 4096 * recipSum 19 := by
    rw [recipSum_mul (by norm_num) (by norm_num) (by norm_num), recipSum_pow (by norm_num)]
    norm_num [sum_range_succ]
  unfold recipSum at h2 h3
  rw [h3] at h1 h2
  rw [h2] at h1
  unfold evenModuli
  linarith

/-- The odd primes. -/
def oddPrimes : Fin 6 → ℕ := ![3, 5, 7, 11, 13, 17]

theorem oddPrimes_prime (k : Fin 6) : (oddPrimes k).Prime := by
  fin_cases k <;> norm_num [oddPrimes]

theorem oddPrimes_injective : Function.Injective oddPrimes := by decide

theorem prime_dvd_odd {q : ℕ} (hq : q.Prime) (h : q ∣ 3 ^ 6 * (5 ^ 4 * coreNumber)) :
    ∃ k, oddPrimes k = q := by
  unfold coreNumber at h
  have key : ∀ a e : ℕ, a.Prime → q ∣ a ^ e → a = q := fun a e ha hd =>
    ((Nat.prime_dvd_prime_iff_eq hq ha).1 (hq.dvd_of_dvd_pow hd)).symm
  rcases hq.dvd_mul.1 h with h | h
  · exact ⟨0, key 3 6 (by norm_num) h⟩
  rcases hq.dvd_mul.1 h with h | h
  · exact ⟨1, key 5 4 (by norm_num) h⟩
  rcases hq.dvd_mul.1 h with h | h
  · exact ⟨2, key 7 3 (by norm_num) h⟩
  rcases hq.dvd_mul.1 h with h | h
  · exact ⟨3, key 11 2 (by norm_num) h⟩
  rcases hq.dvd_mul.1 h with h | h
  · exact ⟨4, key 13 2 (by norm_num) h⟩
  · exact ⟨5, key 17 2 (by norm_num) h⟩

theorem odd_dvd_total {m : ℕ} (hm : m ∈ oddModuli) : m ∣ 3 ^ 6 * (5 ^ 4 * coreNumber) :=
  Nat.dvd_of_mem_divisors (mem_sdiff.1 hm).1

theorem three_or_five {m : ℕ} (hm : m ∈ oddModuli) : 3 ∣ m ∨ 5 ∣ m := by
  by_contra hcon
  rw [not_or] at hcon
  have h3 : m.Coprime (3 ^ 6) :=
    (((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hcon.1).pow_left 6).symm
  have h5 : m.Coprime (5 ^ 4) :=
    (((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hcon.2).pow_left 4).symm
  have h := h5.dvd_of_dvd_mul_left (h3.dvd_of_dvd_mul_left (odd_dvd_total hm))
  exact (mem_sdiff.1 hm).2 (Nat.mem_divisors.2 ⟨h, core_pos.ne'⟩)

theorem over_odd : Over oddPrimes oddModuli := by
  intro m hm
  refine ⟨?_, fun q hq hqm => prime_dvd_odd hq (hqm.trans (odd_dvd_total hm))⟩
  have h0 : 0 < m := Nat.pos_of_mem_divisors (mem_sdiff.1 hm).1
  rcases three_or_five hm with h | h
  · have := Nat.le_of_dvd h0 h
    omega
  · have := Nat.le_of_dvd h0 h
    omega

theorem weight_odd_eq_zero {T : Finset (Fin 6)} (h0 : 0 ∉ T) (h1 : 1 ∉ T) :
    weight oddPrimes oddModuli T = 0 := by
  unfold weight
  rw [filter_false_of_mem, sum_empty]
  rintro m hm rfl
  rcases three_or_five hm with h | h
  · exact h0 (mem_supp.2 h)
  · exact h1 (mem_supp.2 h)

/-- The bounds for the six odd primes. -/
def x6 : Fin 6 → ℚ := ![1 / 2, 1 / 4, 1 / 6, 1 / 10, 1 / 12, 1 / 16]

theorem x6_0 : x6 0 = 1 / 2 := rfl

theorem x6_1 : x6 1 = 1 / 4 := rfl

theorem x6_2 : x6 2 = 1 / 6 := rfl

theorem x6_3 : x6 3 = 1 / 10 := rfl

theorem x6_4 : x6 4 = 1 / 12 := rfl

theorem x6_5 : x6 5 = 1 / 16 := rfl

theorem x6_bound (k : Fin 6) : 1 / ((oddPrimes k : ℚ) - 1) ≤ x6 k := by
  refine le_of_eq ?_
  fin_cases k
  · change 1 / (((3 : ℕ) : ℚ) - 1) = 1 / 2
    norm_num
  · change 1 / (((5 : ℕ) : ℚ) - 1) = 1 / 4
    norm_num
  · change 1 / (((7 : ℕ) : ℚ) - 1) = 1 / 6
    norm_num
  · change 1 / (((11 : ℕ) : ℚ) - 1) = 1 / 10
    norm_num
  · change 1 / (((13 : ℕ) : ℚ) - 1) = 1 / 12
    norm_num
  · change 1 / (((17 : ℕ) : ℚ) - 1) = 1 / 16
    norm_num

theorem x6_nonneg (k : Fin 6) : 0 ≤ x6 k := by
  fin_cases k
  · exact x6_0 ▸ by norm_num
  · exact x6_1 ▸ by norm_num
  · exact x6_2 ▸ by norm_num
  · exact x6_3 ▸ by norm_num
  · exact x6_4 ▸ by norm_num
  · exact x6_5 ▸ by norm_num

/-- The sum over the coprime pairs of odd moduli. -/
theorem pairs_odd : coprimeSum oddModuli 2 ≤ 21 / 80 := by
  obtain ⟨w, hw⟩ : ∃ w, w = weight oddPrimes oddModuli := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset (Fin 6), Z = {2, 3, 4, 5} := ⟨_, rfl⟩
  have hw0 : ∀ T, 0 ≤ w T := fun T => by rw [hw]; exact weight_nonneg _ _ T
  have hwx : ∀ T, w T ≤ ∏ k ∈ T, x6 k := fun T => by
    rw [hw]
    exact weight_le oddPrimes_injective oddPrimes_prime over_odd x6_bound T
  have hZ0 : (0 : Fin 6) ∉ Z := by rw [hZ]; decide
  have hZ1 : (1 : Fin 6) ∉ Z := by rw [hZ]; decide
  have hz : ∀ T ⊆ Z, w T = 0 := fun T hT => by
    rw [hw]
    exact weight_odd_eq_zero (fun h => hZ0 (hT h)) fun h => hZ1 (hT h)
  have hdisjZ : ∀ S, disjSum w Z S = 0 := fun S => by
    rw [disjSum_eq]
    exact sum_eq_zero fun T hT => hz T ((mem_powerset.1 hT).trans sdiff_subset)
  have h01 : (0 : Fin 6) ∉ insert 1 Z := by
    rw [mem_insert, not_or]
    exact ⟨by decide, hZ0⟩
  have huniv : (univ : Finset (Finset (Fin 6))) = (insert 0 (insert 1 Z)).powerset := by
    have e : (insert 0 (insert 1 Z) : Finset (Fin 6)) = univ := by
      rw [hZ]
      decide
    rw [e, powerset_univ]
  have h2 := two_mul_coprimeSum fun m hm => (over_odd m hm).1
  rw [pairs_weight oddPrimes_prime over_odd, ← hw] at h2
  have e1 : ∑ S, ∑ T, (if Disjoint S T then w S * w T else 0) =
      pairSum w (insert 0 (insert 1 Z)) := by
    rw [huniv]
    rfl
  have hpairZ : pairSum w Z = 0 := by
    unfold pairSum
    refine sum_eq_zero fun S hS => sum_eq_zero fun T _ => ?_
    rw [hz S (mem_powerset.1 hS), zero_mul, ite_self]
  have hpair1 : pairSum w (insert 1 Z) = 0 := by
    rw [pairSum_insert w hZ1, hpairZ, zero_add]
    simp only [hdisjZ, mul_zero, sum_const_zero]
  rw [e1, pairSum_insert w h01, hpair1, zero_add] at h2
  have h3 : coprimeSum oddModuli 2 =
      ∑ S ∈ (insert 1 Z).powerset, w (insert 0 S) * disjSum w (insert 1 Z) S := by linarith
  rw [h3, sum_powerset_insert hZ1]
  have hzero : ∑ S ∈ Z.powerset, w (insert 0 (insert 1 S)) *
      disjSum w (insert 1 Z) (insert 1 S) = 0 := by
    refine sum_eq_zero fun S _ => ?_
    have : disjSum w (insert 1 Z) (insert 1 S) = 0 := by
      rw [disjSum_eq]
      refine sum_eq_zero fun T hT => hz T fun k hk => ?_
      have := mem_sdiff.1 (mem_powerset.1 hT hk)
      refine (mem_insert.1 this.1).resolve_left ?_
      rintro rfl
      exact this.2 (mem_insert_self _ _)
    rw [this, mul_zero]
  rw [hzero, add_zero]
  have hbound : ∀ S ∈ Z.powerset, w (insert 0 S) * disjSum w (insert 1 Z) S ≤
      (x6 0 * x6 1) * ((∏ k ∈ S, x6 k) * ∏ k ∈ Z \ S, (1 + x6 k)) := by
    intro S hS
    have hS0 : (0 : Fin 6) ∉ S := fun h => hZ0 (mem_powerset.1 hS h)
    have hS1 : (1 : Fin 6) ∉ S := fun h => hZ1 (mem_powerset.1 hS h)
    have b1 : w (insert 0 S) ≤ x6 0 * ∏ k ∈ S, x6 k := by
      have := hwx (insert 0 S)
      rwa [prod_insert hS0] at this
    have b2 : disjSum w (insert 1 Z) S ≤ x6 1 * ∏ k ∈ Z \ S, (1 + x6 k) := by
      rw [disjSum_eq, insert_sdiff_of_notMem _ hS1,
        sum_powerset_insert fun h => hZ1 (mem_sdiff.1 h).1]
      have z1 : ∑ T ∈ (Z \ S).powerset, w T = 0 :=
        sum_eq_zero fun T hT => hz T ((mem_powerset.1 hT).trans sdiff_subset)
      rw [z1, zero_add, prod_one_add, mul_sum]
      refine sum_le_sum fun T hT => ?_
      have := hwx (insert 1 T)
      rwa [prod_insert fun h => hZ1 (mem_sdiff.1 (mem_powerset.1 hT h)).1] at this
    have p1 : 0 ≤ disjSum w (insert 1 Z) S := by
      rw [disjSum_eq]
      exact sum_nonneg fun T _ => hw0 T
    have p2 : 0 ≤ x6 0 * ∏ k ∈ S, x6 k :=
      mul_nonneg (x6_nonneg 0) (prod_nonneg fun k _ => x6_nonneg k)
    refine (mul_le_mul b1 b2 p1 p2).trans (le_of_eq ?_)
    ring
  refine (sum_le_sum hbound).trans ?_
  rw [← mul_sum, ← prod_add, hZ, prod_insert (by decide), prod_insert (by decide),
    prod_insert (by decide), prod_singleton, x6_0, x6_1, x6_2, x6_3, x6_4, x6_5]
  norm_num

/-- There are no three pairwise coprime odd moduli. -/
theorem triples_odd : coprimeSum oddModuli 3 = 0 :=
  triples_eq_zero (by norm_num) (by norm_num) fun _ hm => three_or_five hm

theorem even_dvd_total {m : ℕ} (hm : m ∈ evenModuli) : m ∣ 2 ^ 12 * 19 :=
  Nat.dvd_of_mem_divisors (mem_sdiff.1 hm).1

theorem two_dvd {m : ℕ} (hm : m ∈ evenModuli) : 2 ∣ m := by
  by_contra hcon
  have h2 : m.Coprime (2 ^ 12) :=
    (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hcon).pow_left 12).symm
  have h := h2.dvd_of_dvd_mul_left (even_dvd_total hm)
  exact (mem_sdiff.1 hm).2 (Nat.mem_divisors.2 ⟨h, by norm_num⟩)

theorem coprime_total : Nat.Coprime (2 ^ 12 * 19) (3 ^ 6 * (5 ^ 4 * coreNumber)) := by
  unfold coreNumber
  norm_num

theorem coprime_even_odd {m n : ℕ} (hm : m ∈ evenModuli) (hn : n ∈ oddModuli) : m.Coprime n :=
  Nat.Coprime.of_dvd (even_dvd_total hm) (odd_dvd_total hn) coprime_total

/-- The moduli of the example. -/
def eightModuli : Finset ℕ := evenModuli ∪ oddModuli

theorem one_lt_eight {m : ℕ} (hm : m ∈ eightModuli) : 1 < m := by
  rcases mem_union.1 hm with h | h
  · have h0 : 0 < m := Nat.pos_of_mem_divisors (mem_sdiff.1 h).1
    have := Nat.le_of_dvd h0 (two_dvd h)
    omega
  · exact (over_odd m h).1

/-- The truncated sum of the example. -/
theorem trunc_eight : 1 / 4096 < trunc eightModuli 3 := by
  have hdis : Disjoint evenModuli oddModuli := by
    rw [disjoint_left]
    intro m hm hm'
    have h1 := coprime_even_odd hm hm'
    rw [Nat.coprime_self] at h1
    have := (over_odd m hm').1
    omega
  have hpiv := pivot (f := fun F => trunc F 3) (g := fun F => trunc F 2)
    (fun F m hm => trunc_insert hm 2) hdis fun m hm n hn =>
      Nat.not_coprime_of_dvd_of_dvd one_lt_two (two_dvd hm) (two_dvd hn)
  have e1 : ∑ m ∈ evenModuli, 1 / (m : ℚ) * trunc (coprimeTo oddModuli m) 2 =
      (4095 / 4096 * (20 / 19)) * trunc oddModuli 2 := by
    rw [← sum_even_moduli, sum_mul]
    refine sum_congr rfl fun m hm => ?_
    rw [show coprimeTo oddModuli m = oddModuli from
      filter_true_of_mem fun n hn => coprime_even_odd hm hn]
  have e2 : trunc oddModuli 3 = trunc oddModuli 2 := by
    rw [trunc_three, triples_odd, sub_zero]
  have e3 : trunc oddModuli 2 ≤ -(51 / 2000) := by
    rw [trunc_two, trunc_one, sum_odd]
    have := pairs_odd
    norm_num at this ⊢
    linarith
  unfold eightModuli
  rw [hpiv, e1, e2]
  linarith

/-- The residues. -/
def half (m : ℕ) : ℕ := m / 2

theorem pow_mem_even {i : ℕ} (hi : i < 12) : 2 ^ (i + 1) ∈ evenModuli := by
  unfold evenModuli
  rw [mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
  refine ⟨⟨(pow_dvd_pow 2 (by omega)).trans (dvd_mul_right _ _), by norm_num⟩, fun h => ?_⟩
  have h2 : 2 ∣ 19 := (dvd_pow_self 2 (by omega)).trans h.1
  norm_num at h2

/-- An uncovered integer is divisible by a power of two. -/
theorem dvd_of_uncovered {x : ℕ} (hx : ∀ m ∈ eightModuli, ¬ x ≡ half m [MOD m]) (i : ℕ)
    (hi : i ≤ 12) : 2 ^ i ∣ x := by
  induction i with
  | zero => exact one_dvd x
  | succ i ih =>
    obtain ⟨y, rfl⟩ := ih (by omega)
    have h1 := hx (2 ^ (i + 1)) (mem_union_left _ (pow_mem_even (by omega)))
    rcases Nat.even_or_odd' y with ⟨z, hz | hz⟩
    · exact ⟨z, by rw [hz, pow_succ]; ring⟩
    · refine absurd ?_ h1
      have h2 : half (2 ^ (i + 1)) = 2 ^ i := by
        unfold half
        rw [pow_succ, Nat.mul_div_cancel _ two_pos]
      rw [h2, hz]
      have h3 : 2 ^ i * (2 * z + 1) = 2 ^ i + 2 ^ (i + 1) * z := by
        rw [pow_succ]
        ring
      rw [h3, Nat.ModEq, Nat.add_mul_mod_self_left]

theorem lcm_eight : eightModuli.lcm id = 2 ^ 12 * 19 * (3 ^ 6 * (5 ^ 4 * coreNumber)) := by
  apply Nat.dvd_antisymm
  · refine lcm_dvd fun m hm => ?_
    rcases mem_union.1 hm with h | h
    · exact (even_dvd_total h).trans (dvd_mul_right _ _)
    · exact (odd_dvd_total h).trans (dvd_mul_left _ _)
  · refine coprime_total.mul_dvd_of_dvd_of_dvd ?_ ?_
    · refine dvd_lcm (f := id) (mem_union_left _ ?_)
      unfold evenModuli
      rw [mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
      refine ⟨⟨dvd_rfl, by norm_num⟩, fun h => ?_⟩
      have := Nat.le_of_dvd (by norm_num) h.1
      norm_num at this
    · refine dvd_lcm (f := id) (mem_union_right _ ?_)
      unfold oddModuli
      have h0 := core_pos
      rw [mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
      refine ⟨⟨dvd_rfl, by positivity⟩, fun h => ?_⟩
      have := Nat.le_of_dvd h0 h.1
      omega

theorem primeFactors_eight :
    (eightModuli.lcm id).primeFactors = {2, 3, 5, 7, 11, 13, 17, 19} := by
  have pf : ∀ p k : ℕ, p.Prime → k ≠ 0 → (p ^ k).primeFactors = {p} := fun p k hp hk =>
    Nat.primeFactors_prime_pow hk hp
  rw [lcm_eight]
  unfold coreNumber
  rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num)
    (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul
    (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num)
    (by norm_num), pf 2 12 (by norm_num) (by norm_num), pf 3 6 (by norm_num) (by norm_num),
    pf 5 4 (by norm_num) (by norm_num), pf 7 3 (by norm_num) (by norm_num),
    pf 11 2 (by norm_num) (by norm_num), pf 13 2 (by norm_num) (by norm_num),
    pf 17 2 (by norm_num) (by norm_num), Nat.Prime.primeFactors (by norm_num : Nat.Prime 19)]
  decide

/-- A system that leaves only multiples of a modulus uncovered. -/
theorem uncovered_le {L m : ℕ} (hL : 0 < L) (hm : m ∣ L) (hm1 : 1 < m) {r : ℕ → ℕ}
    {M : Finset ℕ} (h : ∀ x, (∀ n ∈ M, ¬ x ≡ r n [MOD n]) → m ∣ x) :
    uncovered L r M ≤ 1 / m := by
  have hcount := card_class (L := L) (m := m) (Q := 1) (a := 0) (p := fun _ => True) hL hm hm1
    (Nat.coprime_one_right _) (fun _ _ _ _ => trivial) fun _ _ _ _ => trivial
  have hall : #{x ∈ range L | (fun _ => True) x} = L := by
    rw [filter_true_of_mem fun _ _ => trivial, card_range]
  rw [hall] at hcount
  have hle : #{x ∈ range L | ∀ n ∈ M, ¬ x ≡ r n [MOD n]} ≤
      #{x ∈ range L | x ≡ 0 [MOD m] ∧ (fun _ => True) x} := by
    refine card_le_card fun x hx => ?_
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, Nat.modEq_zero_iff_dvd.2 (h x hx.2), trivial⟩
  have hL' : (0 : ℚ) < L := by exact_mod_cast hL
  have hm' : (0 : ℚ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hcount' : (m : ℚ) * (#{x ∈ range L | x ≡ 0 [MOD m] ∧ (fun _ => True) x} : ℚ) = L := by
    exact_mod_cast hcount
  have hle' : (#{x ∈ range L | ∀ n ∈ M, ¬ x ≡ r n [MOD n]} : ℚ) ≤
      (#{x ∈ range L | x ≡ 0 [MOD m] ∧ (fun _ => True) x} : ℚ) := by exact_mod_cast hle
  unfold uncovered
  rw [div_le_iff₀ hL', one_div, inv_mul_eq_div, le_div_iff₀ hm', mul_comm]
  exact (mul_le_mul_of_nonneg_left hle' hm'.le).trans hcount'.le

theorem dvd_total : 4096 ∣ 2 ^ 12 * 19 * (3 ^ 6 * (5 ^ 4 * coreNumber)) :=
  (show 4096 ∣ 2 ^ 12 by norm_num).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))

/-- The uncovered density of the example. -/
theorem uncovered_eight {L : ℕ} (hL : 0 < L) (hdvd : 4096 ∣ L) :
    uncovered L half eightModuli ≤ 1 / 4096 := by
  have h := uncovered_le (r := half) (M := eightModuli) hL hdvd (by norm_num) fun x hx =>
    (show 4096 ∣ 2 ^ 12 by norm_num).trans (dvd_of_uncovered hx 12 le_rfl)
  exact_mod_cast h

/-- The bound fails for the eight primes. -/
theorem main_eight : StatementEight := by
  have hM : ∀ m ∈ eightModuli, 1 < m := fun m hm => one_lt_eight hm
  have hdvd : 4096 ∣ eightModuli.lcm id := lcm_eight ▸ dvd_total
  have hU := uncovered_eight (lcm_pos hM) hdvd
  have hT := trunc_eight
  have hD := density_eq hM half
  have hB := bound_eq eightModuli
  refine ⟨eightModuli, half, hM, primeFactors_eight, ?_⟩
  rw [hD, hB]
  linarith

end CoprimeDensity
