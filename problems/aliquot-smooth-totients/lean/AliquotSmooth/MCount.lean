import AliquotSmooth.Arith

/-!
# Numbers with few odd prime factors

The integers `M ≤ 2 ^ L` whose odd prime factors are at most `y` and at most `J` in number.
-/

set_option autoImplicit false

open Finset

namespace AliquotSmooth

/-- `M ≤ 2 ^ ω(M) φ(M)`. -/
theorem le_two_pow_mul_totient (M : ℕ) : M ≤ 2 ^ #M.primeFactors * Nat.totient M := by
  have h := Nat.totient_mul_prod_primeFactors M
  have h2 : ∏ p ∈ M.primeFactors, p ≤ 2 ^ #M.primeFactors * ∏ p ∈ M.primeFactors, (p - 1) := by
    rw [← prod_const, ← prod_mul_distrib]
    refine prod_le_prod' fun p hp => ?_
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hpos : 0 < ∏ p ∈ M.primeFactors, (p - 1) :=
    prod_pos fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have h3 : M * ∏ p ∈ M.primeFactors, (p - 1) ≤
      2 ^ #M.primeFactors * Nat.totient M * ∏ p ∈ M.primeFactors, (p - 1) := by
    rw [← h]
    calc Nat.totient M * ∏ p ∈ M.primeFactors, p
        ≤ Nat.totient M * (2 ^ #M.primeFactors * ∏ p ∈ M.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h3 hpos

theorem card_primeFactors_le (M : ℕ) : #M.primeFactors ≤ #(oddPrimes M) + 1 := by
  unfold oddPrimes
  have := card_erase_add_one (s := M.primeFactors) (a := 2)
  by_cases h : 2 ∈ M.primeFactors
  · rw [this h]
  · rw [erase_eq_of_notMem h]
    omega

/-- The building blocks: `1` and the powers `p ^ a` with `p ≤ y` prime and `1 ≤ a ≤ L`. -/
def blocks (y L : ℕ) : Finset ℕ :=
  insert 1 ((Nat.primesBelow (y + 1) ×ˢ Icc 1 L).image fun q => q.1 ^ q.2)

theorem card_blocks_le (y L : ℕ) : #(blocks y L) ≤ 1 + (y + 1) * L := by
  unfold blocks
  refine (card_insert_le _ _).trans ?_
  rw [add_comm]
  refine Nat.add_le_add_left ((card_image_le).trans ?_) 1
  rw [card_product, Nat.card_Icc, Nat.add_sub_cancel]
  refine Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans ?_)
  rw [card_range]

/-- The integers built from a power of two and `J` blocks. -/
def built (y L J : ℕ) : Finset ℕ :=
  (range (L + 1) ×ˢ Fintype.piFinset fun _ : Fin J => blocks y L).image
    fun bt => 2 ^ bt.1 * ∏ i, bt.2 i

theorem card_built_le (y L J : ℕ) : #(built y L J) ≤ (L + 1) * (1 + (y + 1) * L) ^ J := by
  unfold built
  refine card_image_le.trans ?_
  rw [card_product, card_range, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_blocks_le y L) J)

theorem factorization_le_of_le {M p L : ℕ} (hp : p.Prime) (hM : M ≠ 0) (hML : M ≤ 2 ^ L) :
    M.factorization p ≤ L := by
  have h1 : p ^ M.factorization p ≤ M := Nat.le_of_dvd (Nat.pos_of_ne_zero hM)
    (Nat.ordProj_dvd M p)
  have h2 : 2 ^ M.factorization p ≤ p ^ M.factorization p := Nat.pow_le_pow_left hp.two_le _
  exact (Nat.pow_le_pow_iff_right (le_refl 2)).1 (h2.trans (h1.trans hML)) |>.trans le_rfl

/-- A product over a finite set through its increasing enumeration. -/
theorem prod_orderEmbOfFin (S : Finset ℕ) (f : ℕ → ℕ) :
    ∏ i : Fin #S, f (S.orderEmbOfFin rfl i) = ∏ p ∈ S, f p := by
  conv_rhs => rw [← map_orderEmbOfFin_univ S rfl]
  rw [prod_map]
  rfl

/-- The padded list of the prime powers of `M` at its odd primes. -/
noncomputable def padded (M : ℕ) (i : ℕ) : ℕ :=
  if h : i < #(oddPrimes M) then
    (oddPrimes M).orderEmbOfFin rfl ⟨i, h⟩ ^
      M.factorization ((oddPrimes M).orderEmbOfFin rfl ⟨i, h⟩)
  else 1

theorem padded_mem {M y L i : ℕ} (hM : M ≠ 0) (hML : M ≤ 2 ^ L)
    (hy : ∀ p ∈ oddPrimes M, p ≤ y) : padded M i ∈ blocks y L := by
  unfold padded blocks
  split_ifs with h
  · set p := (oddPrimes M).orderEmbOfFin rfl ⟨i, h⟩
    have hmem : p ∈ oddPrimes M := orderEmbOfFin_mem _ rfl _
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hmem)
    refine mem_insert_of_mem (mem_image.2 ⟨(p, M.factorization p), ?_, rfl⟩)
    rw [mem_product, mem_Icc]
    refine ⟨Nat.mem_primesBelow.2 ⟨Nat.lt_succ_of_le (hy _ hmem), hpp⟩, ?_,
      factorization_le_of_le hpp hM hML⟩
    exact (hpp.dvd_iff_one_le_factorization hM).1
      (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase hmem))
  · exact mem_insert_self _ _

theorem prod_padded {M J : ℕ} (hJ : #(oddPrimes M) ≤ J) :
    ∏ i : Fin J, padded M i = ∏ p ∈ oddPrimes M, p ^ M.factorization p := by
  rw [Fin.prod_univ_eq_prod_range (padded M) J]
  have h1 : ∏ i ∈ range J, padded M i = ∏ i ∈ range #(oddPrimes M), padded M i := by
    refine (prod_subset (range_subset_range.2 hJ) fun i hi hi' => ?_).symm
    have : ¬ i < #(oddPrimes M) := by simpa using hi'
    unfold padded
    rw [dif_neg this]
  rw [h1, ← Fin.prod_univ_eq_prod_range (padded M) #(oddPrimes M),
    ← prod_orderEmbOfFin (oddPrimes M) fun p => p ^ M.factorization p]
  refine prod_congr rfl fun i _ => ?_
  unfold padded
  rw [dif_pos i.2]

theorem two_pow_mul_prod {M : ℕ} (hM : M ≠ 0) :
    M = 2 ^ M.factorization 2 * ∏ p ∈ oddPrimes M, p ^ M.factorization p := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hM]
  rw [Finsupp.prod, Nat.support_factorization, oddPrimes]
  by_cases h2 : 2 ∈ M.primeFactors
  · rw [mul_prod_erase _ (fun p => p ^ M.factorization p) h2]
  · rw [erase_eq_of_notMem h2, Nat.factorization_eq_zero_of_not_dvd, pow_zero, one_mul]
    intro h
    exact h2 (Nat.mem_primeFactors.2 ⟨Nat.prime_two, h, hM⟩)

/-- Every integer of the kind described is built. -/
theorem mem_built {M y L J : ℕ} (hM : M ≠ 0) (hML : M ≤ 2 ^ L)
    (hy : ∀ p ∈ oddPrimes M, p ≤ y) (hJ : #(oddPrimes M) ≤ J) : M ∈ built y L J := by
  unfold built
  refine mem_image.2 ⟨(M.factorization 2, fun i => padded M i), ?_, ?_⟩
  · rw [mem_product, mem_range, Fintype.mem_piFinset]
    exact ⟨Nat.lt_succ_of_le (factorization_le_of_le Nat.prime_two hM hML),
      fun i => padded_mem hM hML hy⟩
  · change 2 ^ M.factorization 2 * ∏ i : Fin J, padded M i = M
    rw [prod_padded hJ, ← two_pow_mul_prod hM]

end AliquotSmooth
