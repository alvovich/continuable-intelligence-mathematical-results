import CoprimeDensity.Eight

/-!
# Systems that cover all integers

The covering system with the moduli `2, 3, 4, 6, 12` is joined with many multiples of five.
-/

set_option autoImplicit false

open Finset

namespace CoprimeDensity

/-- The moduli of a covering system. -/
def base : Finset ℕ := {2, 3, 4, 6, 12}

/-- The multiples of five. -/
def fives (n : ℕ) : Finset ℕ := (range n).image fun i => 5 * (6 * i + 1)

theorem mem_fives {n m : ℕ} : m ∈ fives n ↔ ∃ i < n, 5 * (6 * i + 1) = m := by
  simp [fives]

theorem five_dvd {n m : ℕ} (hm : m ∈ fives n) : 5 ∣ m := by
  obtain ⟨i, -, rfl⟩ := mem_fives.1 hm
  exact Dvd.intro _ rfl

theorem base_dvd {m : ℕ} (hm : m ∈ base) : m ∣ 12 := by
  simp only [base, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem base_two_or_three {m : ℕ} (hm : m ∈ base) : 2 ∣ m ∨ 3 ∣ m := by
  simp only [base, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem coprime_fives_base {n m m' : ℕ} (hm : m ∈ fives n) (hm' : m' ∈ base) :
    m.Coprime m' := by
  obtain ⟨i, -, rfl⟩ := mem_fives.1 hm
  have h2 : Nat.Coprime (5 * (6 * i + 1)) 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  have h3 : Nat.Coprime (5 * (6 * i + 1)) 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    omega
  have h12 : Nat.Coprime (5 * (6 * i + 1)) 12 :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right h2 h2) h3
  exact Nat.Coprime.coprime_dvd_right (base_dvd hm') h12

/-- The sum of the reciprocals of the multiples of five. -/
def fivesSum (n : ℕ) : ℚ := ∑ m ∈ fives n, (1 / m : ℚ)

theorem fivesSum_ge (n : ℕ) :
    (1 / 30 : ℚ) * ∑ i ∈ range n, (1 / (i + 1) : ℚ) ≤ fivesSum n := by
  rw [fivesSum, fives, sum_image (fun i _ j _ h => by
    have : 5 * (6 * i + 1) = 5 * (6 * j + 1) := h
    omega), mul_sum]
  refine sum_le_sum fun i _ => ?_
  push_cast
  rw [one_div_mul_one_div, one_div_le_one_div (by positivity) (by positivity)]
  nlinarith [(Nat.cast_nonneg i : (0 : ℚ) ≤ i)]

theorem exists_fivesSum (c : ℚ) : ∃ n, c < fivesSum n := by
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨n, hn⟩ := ((Filter.tendsto_atTop.1 h (30 * (c + 1) : ℝ)).exists)
  refine ⟨n, ?_⟩
  have h1 := fivesSum_ge n
  have h2 : (30 * (c + 1) : ℚ) ≤ ∑ i ∈ range n, (1 / (i + 1) : ℚ) := by
    have : ((30 * (c + 1) : ℚ) : ℝ) ≤ ((∑ i ∈ range n, (1 / (i + 1) : ℚ) : ℚ) : ℝ) := by
      push_cast
      exact hn
    exact_mod_cast this
  linarith

theorem one_lt_base {m : ℕ} (hm : m ∈ base) : 1 < m := by
  simp only [base, mem_insert, mem_singleton] at hm
  omega

theorem trunc_two_base : trunc base 2 = -(1 / 12) := by
  have h := two_mul_coprimeSum fun m hm => one_lt_base hm
  have e1 : ∑ m ∈ base, (1 / m : ℚ) = 4 / 3 := by
    unfold base
    norm_num
  have e2 : (∑ m ∈ base, ∑ n ∈ base,
      if m.Coprime n then (1 / m : ℚ) * (1 / n) else 0) = 1 / 2 := by
    unfold base
    norm_num
  rw [e2] at h
  rw [trunc_two, trunc_one, e1]
  linarith

theorem trunc_three_base : trunc base 3 = -(1 / 12) := by
  rw [trunc_three, trunc_two_base,
    triples_eq_zero (by norm_num) (by norm_num) fun _ hm => base_two_or_three hm, sub_zero]

/-- The bound for the union. -/
theorem bound_union (n : ℕ) : bound (fives n ∪ base) = 13 / 12 - fivesSum n / 12 := by
  have hdis : Disjoint (fives n) base := by
    rw [disjoint_left]
    intro m hm hm'
    have h1 := coprime_fives_base hm hm'
    rw [Nat.coprime_self] at h1
    have := one_lt_base hm'
    omega
  have hpiv := pivot (f := fun F => trunc F 3) (g := fun F => trunc F 2)
    (fun F m hm => trunc_insert hm 2) hdis fun m hm k hk =>
      Nat.not_coprime_of_dvd_of_dvd (by norm_num) (five_dvd hm) (five_dvd hk)
  have e1 : ∑ m ∈ fives n, 1 / (m : ℚ) * trunc (coprimeTo base m) 2 =
      fivesSum n * trunc base 2 := by
    rw [fivesSum, sum_mul]
    refine sum_congr rfl fun m hm => ?_
    rw [show coprimeTo base m = base from
      filter_true_of_mem fun k hk => coprime_fives_base hm hk]
  rw [bound_eq, hpiv, e1, trunc_two_base, trunc_three_base]
  ring

/-- The residues of the covering system. -/
def residue (m : ℕ) : ℕ := if m = 4 then 1 else if m = 6 then 5 else if m = 12 then 7 else 0

theorem covered (x : ℕ) : ∃ m ∈ base, x ≡ residue m [MOD m] := by
  have h : x % 2 = 0 ∨ x % 3 = 0 ∨ x % 4 = 1 ∨ x % 6 = 5 ∨ x % 12 = 7 := by omega
  rcases h with h | h | h | h | h
  · exact ⟨2, by simp [base], h⟩
  · exact ⟨3, by simp [base], h⟩
  · exact ⟨4, by simp [base], h⟩
  · exact ⟨6, by simp [base], h⟩
  · exact ⟨12, by simp [base], h⟩

/-- The bound takes arbitrarily small values for systems that cover all integers. -/
theorem main_covering : StatementCovering := by
  intro c
  obtain ⟨n, hn⟩ := exists_fivesSum (13 - 12 * c)
  have hM : ∀ m ∈ fives n ∪ base, 1 < m := by
    intro m hm
    rcases mem_union.1 hm with h | h
    · obtain ⟨i, -, rfl⟩ := mem_fives.1 h
      omega
    · exact one_lt_base h
  refine ⟨fives n ∪ base, residue, hM, ?_, ?_⟩
  · have hL := lcm_pos hM
    have hL' : (((fives n ∪ base).lcm id : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hL.ne'
    unfold density
    rw [filter_true_of_mem fun x _ => ?_, card_range, div_self hL']
    obtain ⟨m, hm, h⟩ := covered x
    exact ⟨m, mem_union_right _ hm, h⟩
  · rw [bound_union]
    linarith

end CoprimeDensity
