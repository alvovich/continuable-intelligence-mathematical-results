import HarmonicComparable.Statement
import HarmonicComparable.Transfer
import HarmonicComparable.Connected
import HarmonicComparable.Residue
import HarmonicComparable.Lower
import HarmonicComparable.Bands

set_option autoImplicit false

/-!
# The main theorem

`large_form`: for `d ≥ D`, `2c ≤ d` (`lower_half`), `2 (B + 1 - a) < d` (`top_short`), so every
prime `p` of `(d/2, d]` satisfies `(B + p) mod p^2 ≤ B - a` (`residue_r1`), and Theorem 11
(`band_exclusion`) forbids `B ≤ d^K`.

`disjoint_bound` (Corollary 13): for every `K` there is `N` such that every disjoint pair
`[c, d]`, `[a, B]` (`d < a`) with an integral sum and `B ≤ d^K` has `B < N`: below the threshold
`D`, `B ≤ d^K < D^K + 1`; above it, `large_form`.

`main`: the pairs of the set of `Statement` either intersect (`two_finite`) or are disjoint with
the larger right end at most the `K`-th power of the smaller one, hence have all ends below `N`.
-/

namespace HarmonicComparable

open Finset

/-- **Large disjoint pairs.** For every `K` there is `D` such that every disjoint pair `[c, d]`,
`[a, B]` with an integral sum and `d ≥ D` has `2c ≤ d`, `2 (B + 1 - a) < d` and `d^K < B`. -/
theorem large_form (K : ℕ) : ∃ D : ℕ, ∀ c d a B : ℕ, 1 ≤ c → c ≤ d → d < a → a ≤ B → D ≤ d →
    (∃ z : ℤ, (∑ n ∈ Finset.Icc c d, (1 : ℚ) / n)
      + (∑ n ∈ Finset.Icc a B, (1 : ℚ) / n) = z) →
    2 * c ≤ d ∧ 2 * (B + 1 - a) < d ∧ d ^ K < B := by
  obtain ⟨DR, hR⟩ := band_exclusion K
  obtain ⟨DK, hDK⟩ := top_short
  refine ⟨DR + DK + 11 + 32 * (2 * 32 * (32 : ℕ).factorial),
    fun c d a B hc1 hcd hda haB hdD hz => ?_⟩
  have hlow := lower_half c d a B hc1 hcd hda haB (by omega) (by omega) hz
  have htop := hDK c d a B hc1 hcd hda haB (by omega) hz
  refine ⟨hlow, htop, ?_⟩
  by_contra hBK
  push Not at hBK
  have hres : ∀ p, p.Prime → d < 2 * p → p ≤ d → (B + p) % p ^ 2 ≤ B - a := by
    intro p hp h2p hpd
    refine residue_r1 c d (B - a) B p hp hc1 (by omega) h2p hpd (by omega) (by omega) ?_
    rw [show B - (B - a) = a by omega]
    exact hz
  exact hR d (B - a) B (by omega) (by omega) (by omega) hBK hres

/-- **Corollary 13.** -/
theorem disjoint_bound (K : ℕ) : ∃ N : ℕ, ∀ c d a B : ℕ, 1 ≤ c → c ≤ d → d < a → a ≤ B →
    B ≤ d ^ K → (∃ z : ℤ, (∑ n ∈ Finset.Icc c d, (1 : ℚ) / n)
      + (∑ n ∈ Finset.Icc a B, (1 : ℚ) / n) = z) → B < N := by
  obtain ⟨D, hD⟩ := large_form K
  refine ⟨D ^ K + 1, fun c d a B hc1 hcd hda haB hBK hz => ?_⟩
  by_cases hdD : d < D
  · exact Nat.lt_succ_of_le (hBK.trans (Nat.pow_le_pow_left hdD.le K))
  push Not at hdD
  have := (hD c d a B hc1 hcd hda haB hdD hz).2.2
  omega

/-- Two intervals of `ℕ+` that do not intersect lie one below the other. -/
theorem disjoint_or (x0 y0 x1 y1 : ℕ+) (h0 : x0 ≤ y0) (h1 : x1 ≤ y1)
    (hn : ¬ (Set.Icc x0 y0 ∩ Set.Icc x1 y1).Nonempty) : y0 < x1 ∨ y1 < x0 := by
  by_contra hc
  push Not at hc
  exact hn ⟨max x0 x1, ⟨le_max_left _ _, max_le h0 hc.1⟩, ⟨le_max_right _ _, max_le hc.2 h1⟩⟩

/-- The sum of a pair as an integer. -/
theorem pair_sum_int (I : Fin 2 → ℕ+ × ℕ+) (n : ℕ+)
    (hn : (∑ j : Fin 2, ∑ nⱼ ∈ Set.Icc (I j).1 (I j).2, (nⱼ⁻¹ : ℚ)) = n) :
    ∃ z : ℤ, (∑ m ∈ Finset.Icc ((I 0).1 : ℕ) (I 0).2, (1 : ℚ) / m)
      + (∑ m ∈ Finset.Icc ((I 1).1 : ℕ) (I 1).2, (1 : ℚ) / m) = z := by
  rw [Fin.sum_univ_two, sum_Icc_pnat, sum_Icc_pnat] at hn
  exact ⟨((n : ℕ) : ℤ), by rw [hn]; simp⟩

/-- A disjoint pair of the set of `Statement` has all its ends below `N`. -/
theorem ends_lt (K N : ℕ)
    (hN : ∀ c d a B : ℕ, 1 ≤ c → c ≤ d → d < a → a ≤ B → B ≤ d ^ K →
      (∃ z : ℤ, (∑ n ∈ Finset.Icc c d, (1 : ℚ) / n)
        + (∑ n ∈ Finset.Icc a B, (1 : ℚ) / n) = z) → B < N)
    (I : Fin 2 → ℕ+ × ℕ+)
    (hI : ∀ j, (I j).1 ≤ (I j).2 ∧
      ∃ n : ℕ+, (∑ j : Fin 2, ∑ nⱼ ∈ Set.Icc (I j).1 (I j).2, (nⱼ⁻¹ : ℚ)) = n)
    (hK : max (I 0).2 (I 1).2 ≤ (min (I 0).2 (I 1).2) ^ K)
    (hdis : ¬ (Set.Icc (I 0).1 (I 0).2 ∩ Set.Icc (I 1).1 (I 1).2).Nonempty) :
    ∀ j, ((I j).2 : ℕ) < N := by
  obtain ⟨n, hn⟩ := (hI 0).2
  obtain ⟨z, hz⟩ := pair_sum_int I n hn
  have h0 := (PNat.coe_le_coe _ _).2 (hI 0).1
  have h1 := (PNat.coe_le_coe _ _).2 (hI 1).1
  rcases disjoint_or _ _ _ _ (hI 0).1 (hI 1).1 hdis with hlt | hlt
  · have hlt' : ((I 0).2 : ℕ) < (I 1).1 := (PNat.coe_lt_coe _ _).2 hlt
    rw [max_eq_right (le_of_lt (lt_of_lt_of_le hlt (hI 1).1)),
      min_eq_left (le_of_lt (lt_of_lt_of_le hlt (hI 1).1))] at hK
    have hK' : ((I 1).2 : ℕ) ≤ ((I 0).2 : ℕ) ^ K := by
      rw [← PNat.pow_coe]; exact (PNat.coe_le_coe _ _).2 hK
    have hB := hN _ _ _ _ (I 0).1.pos h0 hlt' h1 hK' ⟨z, hz⟩
    intro j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue]; omega
    · exact hB
  · have hlt' : ((I 1).2 : ℕ) < (I 0).1 := (PNat.coe_lt_coe _ _).2 hlt
    rw [max_eq_left (le_of_lt (lt_of_lt_of_le hlt (hI 0).1)),
      min_eq_right (le_of_lt (lt_of_lt_of_le hlt (hI 0).1))] at hK
    have hK' : ((I 0).2 : ℕ) ≤ ((I 1).2 : ℕ) ^ K := by
      rw [← PNat.pow_coe]; exact (PNat.coe_le_coe _ _).2 hK
    have hB := hN _ _ _ _ (I 1).1.pos h1 hlt' h0 hK' ⟨z, by rw [add_comm]; exact hz⟩
    intro j
    fin_cases j
    · exact hB
    · simp only [Fin.mk_one, Fin.isValue]; omega

/-- **Main theorem.** For every `K`, the pairs of intervals of the set of `erdos_288` whose larger
right end is at most the `K`-th power of the smaller right end form a finite set. -/
theorem main : Statement := by
  intro K
  obtain ⟨N, hN⟩ := disjoint_bound K
  have hbox : Set.Finite (Set.univ.pi fun _ : Fin 2 =>
      Set.Iic (Nat.succPNat N, Nat.succPNat N)) :=
    Set.Finite.pi fun _ => Set.finite_Iic _
  refine (two_finite.union hbox).subset ?_
  rintro I ⟨hI, hK⟩
  by_cases hint : (Set.Icc (I 0).1 (I 0).2 ∩ Set.Icc (I 1).1 (I 1).2).Nonempty
  · exact Or.inl ⟨hI, hint⟩
  · refine Or.inr ?_
    rw [Set.mem_univ_pi]
    intro j
    have hb := ends_lt K N hN I hI hK hint j
    have hj := (PNat.coe_le_coe _ _).2 (hI j).1
    rw [Set.mem_Iic, Prod.le_def]
    constructor
    · rw [← PNat.coe_le_coe, Nat.succPNat_coe]
      omega
    · rw [← PNat.coe_le_coe, Nat.succPNat_coe]
      omega

end HarmonicComparable
