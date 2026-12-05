import AliquotSmooth.Smooth
import AliquotSmooth.MCount
import AliquotSmooth.Pieces

/-!
# The decomposition

The integers below `N` whose sum of proper divisors is a smooth totient fall into six pieces; the
last one is counted through the pair `(n / P(n), s(n))`.
-/

set_option autoImplicit false

open Finset

namespace AliquotSmooth

theorem one_le_aliquot {m : ℕ} (hm : 2 ≤ m) : 1 ≤ aliquot m := by
  unfold aliquot
  have h1 : 1 ∈ m.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.2 hm
  exact single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) h1

/-- The largest prime factor. -/
def topPrime (n : ℕ) : ℕ := n.primeFactors.sup id

theorem topPrime_mem {n : ℕ} (h : n.primeFactors.Nonempty) : topPrime n ∈ n.primeFactors := by
  obtain ⟨p, hp, hp'⟩ := exists_mem_eq_sup _ h id
  rw [topPrime, hp']
  exact hp

theorem le_topPrime {n p : ℕ} (hp : p ∈ n.primeFactors) : p ≤ topPrime n :=
  le_sup (f := id) hp

open Classical in
/-- The six pieces. -/
theorem card_le_pieces (N J y1 y2 L : ℕ) (η : ℝ) (hη : 0 ≤ η)
    (hY2 : ∀ p : ℕ, (p : ℝ) ≤ ((N : ℝ) * N) ^ η → p ≤ y2) (hL : 2 ^ J * (N * N) ≤ 2 ^ L) :
    #{n ∈ range N | aliquot n ∈ smoothTotients η} ≤
      #{n ∈ range N | 2 ^ J ∣ n} + #(smoothBelow N y1) +
        #{n ∈ range N | n ≠ 0 ∧ ∃ q, q.Prime ∧ y1 < q ∧ q ^ 2 ∣ n} +
        ∑ j ∈ range J, #{m ∈ range N | #(simplePrimes m) ≤ j} + #{n ∈ range N | n.Prime} +
        (N / (y1 + 1) + 1) * #(built y2 L J) := by
  set G := {n ∈ range N | aliquot n ∈ smoothTotients η}
  set S0 := {n ∈ range N | 2 ^ J ∣ n}
  set S1 := smoothBelow N y1
  set S1' := {n ∈ range N | n ≠ 0 ∧ ∃ q, q.Prime ∧ y1 < q ∧ q ^ 2 ∣ n}
  set S2 := (range J).biUnion fun j =>
    {n ∈ range N | ∃ m, n = 2 ^ j * m ∧ #(simplePrimes m) ≤ j}
  set S3 := {n ∈ range N | n.Prime}
  set R := {n ∈ G | n ∉ S0 ∧ n ∉ S1 ∧ n ∉ S1' ∧ n ∉ S2 ∧ n ∉ S3}
  have hcover : G ⊆ S0 ∪ S1 ∪ S1' ∪ S2 ∪ S3 ∪ R := by
    intro n hn
    by_cases h0 : n ∈ S0
    · simp [h0]
    by_cases h1 : n ∈ S1
    · simp [h1]
    by_cases h1' : n ∈ S1'
    · simp [h1']
    by_cases h2 : n ∈ S2
    · simp [h2]
    by_cases h3 : n ∈ S3
    · simp [h3]
    refine mem_union_right _ (mem_filter.2 ⟨hn, h0, h1, h1', h2, h3⟩)
  have hS2 : #S2 ≤ ∑ j ∈ range J, #{m ∈ range N | #(simplePrimes m) ≤ j} :=
    card_biUnion_le.trans (sum_le_sum fun j _ => card_two_pow_mul_le N j)
  -- the rest
  set F : ℕ → ℕ × ℕ := fun n => (n / topPrime n, aliquot n)
  have hmaps : ∀ n ∈ R, F n ∈ range (N / (y1 + 1) + 1) ×ˢ (built y2 L J).image Nat.totient := by
    intro n hn
    obtain ⟨hnG, h0, h1, h1', h2, h3⟩ := mem_filter.1 hn
    obtain ⟨hnN, M, hM0, hMn, hMy⟩ := mem_filter.1 hnG
    rw [mem_range] at hnN
    have hn0 : n ≠ 0 := fun h => h0 (mem_filter.2 ⟨mem_range.2 hnN, h ▸ dvd_zero _⟩)
    -- a large prime factor
    have hbig : ∃ p ∈ n.primeFactors, y1 < p := by
      by_contra hcon
      push Not at hcon
      exact h1 (mem_filter.2 ⟨mem_range.2 hnN, hn0, hcon⟩)
    obtain ⟨p, hp, hyp⟩ := hbig
    have hq := topPrime_mem ⟨p, hp⟩
    have hqp : p ≤ topPrime n := le_topPrime hp
    have hqq := Nat.prime_of_mem_primeFactors hq
    have hqn := Nat.dvd_of_mem_primeFactors hq
    have hq2 : ¬ topPrime n ^ 2 ∣ n := fun h =>
      h1' (mem_filter.2 ⟨mem_range.2 hnN, hn0, topPrime n, hqq, by omega, h⟩)
    have hn : n / topPrime n * topPrime n = n := Nat.div_mul_cancel hqn
    refine mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le ?_), ?_⟩
    · rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]
      calc n / topPrime n * (y1 + 1) ≤ n / topPrime n * topPrime n :=
            Nat.mul_le_mul_left _ (by omega)
        _ = n := hn
        _ ≤ N := hnN.le
    · -- the value is a smooth totient of the right kind
      obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd hn0
      have hkJ : k < J := by
        by_contra hk
        push Not at hk
        exact h0 (mem_filter.2 ⟨mem_range.2 hnN,
          hkm ▸ (pow_dvd_pow 2 hk).trans (dvd_mul_right _ _)⟩)
      have hsimple : k + 1 ≤ #(simplePrimes m) := by
        by_contra hs
        push Not at hs
        exact h2 (mem_biUnion.2 ⟨k, mem_range.2 hkJ,
          mem_filter.2 ⟨mem_range.2 hnN, m, hkm, by omega⟩⟩)
      have hσ : 2 ^ (k + 1) ∣ sigma m := (pow_dvd_pow 2 hsimple).trans (two_pow_dvd_sigma hm)
      have hodd : #(oddPrimes M) ≤ k := card_oddPrimes_le hm hσ (by rw [hMn, hkm])
      have hval : aliquot n ≤ N * N :=
        (aliquot_le n).trans (Nat.mul_le_mul hnN.le hnN.le)
      have hy : ∀ p ∈ oddPrimes M, p ≤ y2 := by
        intro p hp
        refine hY2 p ((hMy p (mem_of_mem_erase hp)).trans ?_)
        refine Real.rpow_le_rpow (by positivity) ?_ hη
        exact_mod_cast hval
      have hML : M ≤ 2 ^ L := by
        refine (le_two_pow_mul_totient M).trans (le_trans ?_ hL)
        rw [hMn]
        refine Nat.mul_le_mul (pow_le_pow_right₀ (by norm_num) ?_) hval
        exact (card_primeFactors_le M).trans (by omega)
      refine mem_image.2 ⟨M, mem_built hM0.ne' hML hy (by omega), hMn⟩
  have hinj : Set.InjOn F R := by
    intro n hn n' hn' hF
    have hF1 : n / topPrime n = n' / topPrime n' := congrArg Prod.fst hF
    have hF2 : aliquot n = aliquot n' := congrArg Prod.snd hF
    have prep : ∀ x ∈ R, 2 ≤ x / topPrime x ∧ (topPrime x).Prime ∧
        ¬ topPrime x ∣ x / topPrime x ∧ x / topPrime x * topPrime x = x := by
      intro x hx
      obtain ⟨hxG, h0, h1, h1', h2, h3⟩ := mem_filter.1 hx
      obtain ⟨hxN, -⟩ := mem_filter.1 hxG
      rw [mem_range] at hxN
      have hx0 : x ≠ 0 := fun h => h0 (mem_filter.2 ⟨mem_range.2 hxN, h ▸ dvd_zero _⟩)
      have hbig : x.primeFactors.Nonempty := by
        by_contra hcon
        rw [not_nonempty_iff_eq_empty] at hcon
        refine h1 (mem_filter.2 ⟨mem_range.2 hxN, hx0, fun p hp => ?_⟩)
        rw [hcon] at hp
        exact absurd hp (notMem_empty p)
      have hq := topPrime_mem hbig
      have hqq := Nat.prime_of_mem_primeFactors hq
      have hqx := Nat.dvd_of_mem_primeFactors hq
      have hxq : x / topPrime x * topPrime x = x := Nat.div_mul_cancel hqx
      have hq2 : ¬ topPrime x ^ 2 ∣ x := by
        intro h
        by_cases hy : y1 < topPrime x
        · exact h1' (mem_filter.2 ⟨mem_range.2 hxN, hx0, topPrime x, hqq, hy, h⟩)
        · push Not at hy
          refine h1 (mem_filter.2 ⟨mem_range.2 hxN, hx0, fun p hp => ?_⟩)
          exact (le_topPrime hp).trans hy
      refine ⟨?_, hqq, fun h => hq2 ?_, hxq⟩
      · rcases Nat.lt_or_ge (x / topPrime x) 2 with hlt | hge
        · interval_cases h : x / topPrime x
          · rw [zero_mul] at hxq
            exact absurd hxq.symm hx0
          · rw [one_mul] at hxq
            exact absurd (mem_filter.2 ⟨mem_range.2 hxN, hxq ▸ hqq⟩) h3
        · exact hge
      · obtain ⟨c, hc⟩ := h
        refine ⟨c, ?_⟩
        calc x = x / topPrime x * topPrime x := hxq.symm
          _ = topPrime x * c * topPrime x := by rw [hc]
          _ = topPrime x ^ 2 * c := by ring
    obtain ⟨hm, hq, hqm, hn⟩ := prep n hn
    obtain ⟨hm', hq', hqm', hn'⟩ := prep n' hn'
    have e1 := aliquot_mul_prime hq hqm
    have e2 := aliquot_mul_prime hq' hqm'
    rw [hn] at e1
    rw [hn', ← hF1] at e2
    rw [hF2, e2] at e1
    have hpos := one_le_aliquot hm
    have hqeq : topPrime n' = topPrime n := by
      have := Nat.eq_of_mul_eq_mul_right hpos (by linarith :
        topPrime n' * aliquot (n / topPrime n) = topPrime n * aliquot (n / topPrime n))
      exact this
    rw [← hn, ← hn', ← hF1, hqeq]
  have hR : #R ≤ (N / (y1 + 1) + 1) * #(built y2 L J) := by
    refine (card_le_card_of_injOn F hmaps hinj).trans ?_
    rw [card_product, card_range]
    exact Nat.mul_le_mul_left _ card_image_le
  calc #G ≤ #(S0 ∪ S1 ∪ S1' ∪ S2 ∪ S3 ∪ R) := card_le_card hcover
    _ ≤ #S0 + #S1 + #S1' + #S2 + #S3 + #R := by
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        exact card_union_le _ _
    _ ≤ _ := by
        have := hR
        omega

end AliquotSmooth
