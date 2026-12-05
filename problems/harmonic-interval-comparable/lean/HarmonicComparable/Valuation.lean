import Mathlib

set_option autoImplicit false

/-!
# The coefficient sieve (Lemma 3 of the note)

For `K` intervals `[x j, y j]` of positive integers with upper ends at most `B` and a prime `p`
with `K * ⌊B/p⌋ * ⌊B/p⌋! < p`, an integral sum of the reciprocals forces every element of every
interval to be prime to `p`. The multiples of `p` contribute `(1/p) * Σ_j Σ_{i ∈ J j} 1/i` with
`J j ⊆ [1, ⌊B/p⌋]`, and the inner double sum is a `p`-adic unit (numerator between `1` and
`K * c * c!` over the denominator `c!`, `c = ⌊B/p⌋`).

`padicNorm_one_div` is copied from the Lean project of the note on intervals whose
harmonic sum and a unit fraction add up to one; the double-sum
lemma and the sieve generalise its `padicNorm_sum_eq_one` and `prime_dvd` (one interval, weight one)
to `K` intervals (weights at most `K`).
-/

namespace HarmonicComparable

theorem padicNorm_one_div {p : ℕ} [Fact p.Prime] {m : ℕ} (h : ¬ p ∣ m) :
    padicNorm p ((1 : ℚ) / m) = 1 := by
  rw [padicNorm.div, padicNorm.one, (padicNorm.nat_eq_one_iff m).2 h, div_one]

/-- A nonempty double sum of reciprocals of integers in `[1, c]`, with an outer index set of
cardinality `K` and `K * c * c! < p`, is a `p`-adic unit. -/
theorem padicNorm_double_sum_eq_one {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] {c : ℕ}
    (J : ι → Finset ℕ) (hJ : ∀ j, J j ⊆ Finset.Icc 1 c) (hne : ∃ j, (J j).Nonempty)
    (hc : Fintype.card ι * c * c.factorial < p) :
    padicNorm p (∑ j, ∑ i ∈ J j, (1 : ℚ) / i) = 1 := by
  have hmem : ∀ j, ∀ i ∈ J j, 1 ≤ i ∧ i ≤ c := fun j i hi => Finset.mem_Icc.1 (hJ j hi)
  set S : ℕ := ∑ j, ∑ i ∈ J j, c.factorial / i with hS
  have hfac : 0 < c.factorial := c.factorial_pos
  have hsum : ∑ j, ∑ i ∈ J j, (1 : ℚ) / i = (S : ℚ) / (c.factorial : ℕ) := by
    rw [hS, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 := hmem j i hi
    have hi0 : (i : ℚ) ≠ 0 := by
      have : i ≠ 0 := by omega
      exact_mod_cast this
    have hf0 : ((c.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hfac.ne'
    rw [Nat.cast_div (Nat.dvd_factorial h1.1 h1.2) hi0]
    field_simp
  obtain ⟨j0, hj0⟩ := hne
  obtain ⟨i0, hi0⟩ := hj0
  have h10 := hmem j0 i0 hi0
  have hSpos : 0 < S := by
    have hpos : 0 < c.factorial / i0 :=
      Nat.div_pos (h10.2.trans (Nat.self_le_factorial c)) h10.1
    calc 0 < c.factorial / i0 := hpos
      _ ≤ ∑ i ∈ J j0, c.factorial / i :=
          Finset.single_le_sum (f := fun i => c.factorial / i) (fun _ _ => Nat.zero_le _) hi0
      _ ≤ S := Finset.single_le_sum (f := fun j => ∑ i ∈ J j, c.factorial / i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0)
  have hSle : S ≤ Fintype.card ι * c * c.factorial := by
    calc S ≤ ∑ _j : ι, c * c.factorial := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc ∑ i ∈ J j, c.factorial / i ≤ ∑ _i ∈ J j, c.factorial :=
                Finset.sum_le_sum fun i _ => Nat.div_le_self _ _
            _ = (J j).card * c.factorial := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ c * c.factorial := by
              refine Nat.mul_le_mul_right _ ?_
              have := Finset.card_le_card (hJ j)
              rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
      _ = Fintype.card ι * c * c.factorial := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_assoc]
  have hc1 : 1 ≤ c := h10.1.trans h10.2
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨j0⟩
  have h1 : ¬ p ∣ S := fun h => by
    have := Nat.le_of_dvd hSpos h
    omega
  have h2 : ¬ p ∣ c.factorial := fun h => by
    have h3 := Nat.le_of_dvd hfac h
    have h4 : c.factorial ≤ Fintype.card ι * c * c.factorial :=
      Nat.le_mul_of_pos_left c.factorial (Nat.mul_pos hcard hc1)
    omega
  rw [hsum, padicNorm.div, (padicNorm.nat_eq_one_iff _).2 h1,
    (padicNorm.nat_eq_one_iff _).2 h2, div_one]

/-- **Lemma 3** (coefficient sieve). Let `K` intervals `[x j, y j]` of positive integers have upper
ends at most `B`, let `p` be prime with `K * ⌊B/p⌋ * ⌊B/p⌋! < p`, and let the sum of the reciprocals
of all their elements (with multiplicity over the intervals) be an integer. Then no element of any
of the intervals is divisible by `p`. -/
theorem sieve {ι : Type*} [Fintype ι] {x y : ι → ℕ} {p B : ℕ} (hp : p.Prime)
    (hx : ∀ j, 1 ≤ x j) (hy : ∀ j, y j ≤ B)
    (hc : Fintype.card ι * (B / p) * (B / p).factorial < p)
    (hz : ∃ z : ℤ, ∑ j, ∑ m ∈ Finset.Icc (x j) (y j), (1 : ℚ) / m = z) :
    ∀ j, ∀ m ∈ Finset.Icc (x j) (y j), ¬ p ∣ m := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz⟩ := hz
  intro j0 m0 hm0 hd0
  have hp0 : 0 < p := hp.pos
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp0.ne'
  set J : ι → Finset ℕ := fun j => (Finset.Icc 1 (B / p)).filter fun i => x j ≤ p * i ∧ p * i ≤ y j
    with hJ
  have hT : ∀ j, (Finset.Icc (x j) (y j)).filter (fun m => p ∣ m) = (J j).image fun i => p * i := by
    intro j
    ext m
    simp only [hJ, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, i, rfl⟩
      refine ⟨i, ⟨⟨?_, ?_⟩, h1, h2⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos i with h | h
        · subst h
          have := hx j
          omega
        · exact h
      · rw [Nat.le_div_iff_mul_le hp0, Nat.mul_comm]
        exact h2.trans (hy j)
    · rintro ⟨i, ⟨-, h1, h2⟩, rfl⟩
      exact ⟨⟨h1, h2⟩, Dvd.intro i rfl⟩
  have hne : ∃ j, (J j).Nonempty := by
    have hmem : m0 ∈ (Finset.Icc (x j0) (y j0)).filter (fun m => p ∣ m) :=
      Finset.mem_filter.2 ⟨hm0, hd0⟩
    rw [hT j0] at hmem
    obtain ⟨i, hi, -⟩ := Finset.mem_image.1 hmem
    exact ⟨j0, i, hi⟩
  have hone := padicNorm_double_sum_eq_one J (fun j => Finset.filter_subset _ _) hne hc
  have hsplit : ∀ j, ∑ m ∈ Finset.Icc (x j) (y j), (1 : ℚ) / m
      = (∑ i ∈ J j, (1 : ℚ) / i) / p
        + ∑ m ∈ (Finset.Icc (x j) (y j)).filter (fun m => ¬ p ∣ m), (1 : ℚ) / m := by
    intro j
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (x j) (y j)) (fun m => p ∣ m), hT j,
      Finset.sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp0 h, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rw [div_div, mul_comm]
  set X : ℚ := ∑ j, ∑ i ∈ J j, (1 : ℚ) / i with hX
  set R : ℚ := ∑ j, ∑ m ∈ (Finset.Icc (x j) (y j)).filter (fun m => ¬ p ∣ m), (1 : ℚ) / m
    with hR
  have htot : ∑ j, ∑ m ∈ Finset.Icc (x j) (y j), (1 : ℚ) / m = X / p + R := by
    rw [hX, hR, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hsplit j
  rw [htot] at hz
  have hXeq : X = p * (z - R) := by
    have h1 : X / p = z - R := by linarith
    rw [← h1]
    field_simp
  have hRle : padicNorm p R ≤ 1 := by
    refine padicNorm.sum_le' (fun j _ => ?_) zero_le_one
    refine padicNorm.sum_le' (fun m hm => ?_) zero_le_one
    exact (padicNorm_one_div (Finset.mem_filter.1 hm).2).le
  have hzle : padicNorm p (z : ℚ) ≤ 1 := padicNorm.of_int z
  have h2 : padicNorm p ((z : ℚ) - R) ≤ 1 := padicNorm.sub.trans (max_le hzle hRle)
  have h3 : padicNorm p X < 1 := by
    rw [hXeq, padicNorm.mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (padicNorm.nonneg _)
      padicNorm.padicNorm_p_lt_one_of_prime h2
  exact h3.ne hone

end HarmonicComparable
