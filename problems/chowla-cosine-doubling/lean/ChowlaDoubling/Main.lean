import ChowlaDoubling.Interval
import ChowlaDoubling.Regular

/-!
# Sets with a part of small doubling
-/

set_option autoImplicit false

open Finset
open scoped Pointwise

namespace ChowlaDoubling

/-- The frequencies together with zero have small doubling. -/
theorem card_insert_add_le (A : Finset ℕ) {K : ℝ}
    (hK : (#(A + A) : ℝ) ≤ K * #A) :
    (#(insert 0 (freq A) + insert 0 (freq A)) : ℝ) ≤ (|K| + 2) * #(insert 0 (freq A)) := by
  have hsub : insert 0 (freq A) + insert 0 (freq A) ⊆ freq (A + A) ∪ insert 0 (freq A) := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
    rw [mem_insert] at hx hy
    rcases hx with rfl | hx
    · rw [zero_add]
      exact mem_union_right _ (mem_insert.2 hy)
    rcases hy with rfl | hy
    · rw [add_zero]
      exact mem_union_right _ (mem_insert.2 (Or.inr hx))
    · obtain ⟨a, ha, rfl⟩ := mem_freq.1 hx
      obtain ⟨b, hb, rfl⟩ := mem_freq.1 hy
      refine mem_union_left _ (mem_freq.2 ⟨a + b, add_mem_add ha hb, ?_⟩)
      push_cast
      ring
  have h1 : #(insert 0 (freq A) + insert 0 (freq A)) ≤ #(A + A) + #(insert 0 (freq A)) := by
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    rw [card_freq]
  have h2 : #A ≤ #(insert 0 (freq A)) := by
    rw [← card_freq A]
    exact card_le_card (subset_insert _ _)
  have h1' : (#(insert 0 (freq A) + insert 0 (freq A)) : ℝ) ≤
      #(A + A) + #(insert 0 (freq A)) := by exact_mod_cast h1
  have h2' : (#A : ℝ) ≤ #(insert 0 (freq A)) := by exact_mod_cast h2
  have h3 : K * (#A : ℝ) ≤ |K| * #(insert 0 (freq A)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self K) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h2' (abs_nonneg K))
  have h4 : (0 : ℝ) ≤ #(insert 0 (freq A)) := Nat.cast_nonneg _
  linarith

/-- A regular scale for a set with a part of small doubling. -/
theorem exists_scale (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A A' : Finset ℕ,
    A'.Nonempty → A' ⊆ A → (#(A' + A') : ℝ) ≤ K * #A' → ∃ X : Finset ℤ, X.Nonempty ∧
      (#X : ℝ) ≤ C * #A ∧ (∀ a ∈ freq A', 1 - ε ≤ phi X a) ∧
      ∑ a ∈ freq A, 2 * phi X a * (1 - phi X a) ≤ 5 / 2 * ε * #A := by
  set K₁ : ℝ := |K| + 2 with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set p : ℕ := ⌈K₁ ^ 5⌉₊ with hp
  set t : ℕ := ⌈1 / ε⌉₊ with ht
  have htε : 1 ≤ t * ε := by
    have := Nat.le_ceil (1 / ε)
    rw [← ht, div_le_iff₀ hε] at this
    exact this
  obtain ⟨R, hR⟩ := exists_regular p hε t 1
  refine ⟨R ^ p * (2 * K₁ ^ 2), by positivity, fun A A' hA' hAA hKA => ?_⟩
  set A₀ : Finset ℤ := insert 0 (freq A') with hA₀
  set D := A₀ - A₀ with hD
  have hA₀ne : A₀.Nonempty := insert_nonempty _ _
  have h0A : (0 : ℤ) ∈ A₀ := mem_insert_self _ _
  have hdoub := card_insert_add_le A' hKA
  obtain ⟨hDcard, p₀, hp₀, hgrow⟩ := exists_growth hA₀ne hdoub
  have hpp : p₀ ≤ p := by
    have : (p₀ : ℝ) ≤ p := hp₀.trans (Nat.le_ceil _)
    exact_mod_cast this
  have h0D : (0 : ℤ) ∈ D := by
    have := sub_mem_sub h0A h0A
    rwa [sub_zero] at this
  have hG : Grows D p := by
    refine ⟨h0D, neg_sub A₀ A₀, fun j => (hgrow j).trans ?_⟩
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hpp)
  have hsubD : freq A' ⊆ D := by
    intro a ha
    have := sub_mem_sub (mem_insert_of_mem ha : a ∈ A₀) h0A
    rwa [sub_zero] at this
  have hfreq : freq A' ⊆ freq A := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := mem_freq.1 ha
    exact mem_freq.2 ⟨n, hAA hn, rfl⟩
  have hin : ∀ r : ℕ, 1 ≤ r → freq A' ⊆ (2 * r) • D := by
    intro r hr a ha
    have h1 : (1 : ℕ) • D ⊆ (2 * r) • D := nsmul_mono h0D (by omega)
    rw [one_nsmul] at h1
    exact h1 (hsubD ha)
  have hstart : (#(freq A) : ℝ) < #(freq A ∩ (2 * 1) • D) + t * (ε * #(freq A)) := by
    have h1 : 0 < #(freq A ∩ (2 * 1) • D) := by
      obtain ⟨a, ha⟩ := hA'
      have ha' : (a : ℤ) ∈ freq A' := mem_freq.2 ⟨a, ha, rfl⟩
      exact card_pos.2 ⟨a, mem_inter.2 ⟨hfreq ha', hin 1 (le_refl 1) ha'⟩⟩
    have h1' : (0 : ℝ) < #(freq A ∩ (2 * 1) • D) := by exact_mod_cast h1
    have h2 : (0 : ℝ) ≤ #(freq A) := Nat.cast_nonneg _
    nlinarith
  obtain ⟨r, s, hr1, hsR, hrs, hstab, hfew⟩ := hR D hG (freq A) 1 (le_refl 1) (le_refl 1) hstart
  have hX0 : (0 : ℤ) ∈ s • D := by
    have := nsmul_mono h0D (Nat.zero_le s)
    rw [zero_nsmul] at this
    exact this (mem_zero.2 rfl)
  have hε' : ∀ a ∈ (2 * r) • D, 1 - ε ≤ phi (s • D) a := fun a ha => phi_ge h0D hstab ha
  refine ⟨s • D, ⟨0, hX0⟩, ?_, fun a ha => hε' a (hin r hr1 ha), ?_⟩
  · -- the size of the set
    obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
    have h1 : (#((j + 1) • D) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ p * #D := by exact_mod_cast hG.2.2 j
    have h2 : ((j + 1 : ℕ) : ℝ) ^ p ≤ (R : ℝ) ^ p := by
      have : ((j + 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast hsR
      gcongr
    have h3 : (#A₀ : ℝ) ≤ 2 * #A := by
      have e1 : #A₀ ≤ #(freq A') + 1 := card_insert_le _ _
      have e2 : #(freq A') ≤ #A := by
        rw [card_freq]
        exact card_le_card hAA
      have e3 : 0 < #A := card_pos.2 (hA'.mono hAA)
      exact_mod_cast (by omega : #A₀ ≤ 2 * #A)
    calc (#((j + 1) • D) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ p * #D := h1
      _ ≤ (R : ℝ) ^ p * (K₁ ^ 2 * #A₀) := by gcongr
      _ ≤ (R : ℝ) ^ p * (K₁ ^ 2 * (2 * #A)) := by gcongr
      _ = R ^ p * (2 * K₁ ^ 2) * #A := by ring
  · -- the variation of the weights
    have hmono : (2 * r) • D ⊆ (2 * s) • D := nsmul_mono h0D (by omega)
    have hpt : ∀ a ∈ freq A, 2 * phi (s • D) a * (1 - phi (s • D) a) ≤
        2 * ε + 1 / 2 * ((if a ∈ (2 * s) • D then 1 else 0) -
          if a ∈ (2 * r) • D then 1 else 0) := by
      intro a _
      have b0 := phi_nonneg (s • D) a
      have b1 := phi_le_one (s • D) a
      by_cases h1 : a ∈ (2 * r) • D
      · rw [if_pos h1, if_pos (hmono h1)]
        have := hε' a h1
        nlinarith
      · rw [if_neg h1]
        by_cases h2 : a ∈ (2 * s) • D
        · rw [if_pos h2]
          nlinarith [sq_nonneg (2 * phi (s • D) a - 1)]
        · rw [if_neg h2, phi_eq_zero hG.2.1 h2]
          simp only [mul_zero, zero_mul, sub_zero, add_zero]
          linarith
    have hind : ∀ T : Finset ℤ, ∑ a ∈ freq A, (if a ∈ T then (1 : ℝ) else 0) =
        #(freq A ∩ T) := by
      intro T
      rw [← filter_mem_eq_inter, card_filter]
      push_cast
      rfl
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_sub_distrib, hind, hind,
      card_freq] at hsum
    rw [card_freq] at hfew
    linarith

/-- The main theorem. -/
theorem main : Statement := by
  intro δ K hδ
  set δ₁ : ℝ := min δ 1 with hδ₁
  have hδ0 : 0 < δ₁ := lt_min hδ one_pos
  have hδ1 : δ₁ ≤ 1 := min_le_right _ _
  have hδδ : δ₁ ≤ δ := min_le_left _ _
  set ε : ℝ := δ₁ / 3000 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨C, hC0, hC⟩ := exists_scale K hε0
  set c : ℝ := min (δ₁ / 20) (δ₁ ^ 2 / (28800 * (C + 1))) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hc1 : c ≤ δ₁ / 20 := min_le_left _ _
  have hc2 : c ≤ δ₁ ^ 2 / (28800 * (C + 1)) := min_le_right _ _
  refine ⟨c, hc0, fun A A' hA h0 hAA hδA hKA => ?_⟩
  by_contra hcon
  have hn : 0 < #A := hA.card_pos
  set n : ℝ := (#A : ℝ) with hndef
  have hn1 : (1 : ℝ) ≤ n := by
    rw [hndef]
    exact_mod_cast hn
  have hA'pos : (0 : ℝ) < #A' := lt_of_lt_of_le (by positivity) hδA
  have hA' : A'.Nonempty := card_pos.1 (by exact_mod_cast hA'pos)
  obtain ⟨X, hXne, hXc, hX1, hX2⟩ := hC A A' hA' hAA hKA
  have hpos := freq_pos h0
  have hfloor := floor_of_not hcon
  have hfreq : freq A' ⊆ freq A := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_freq.1 ha
    exact mem_freq.2 ⟨k, hAA hk, rfl⟩
  have hD : ev (freq A) (phi X) 0 = ∑ a ∈ freq A, 2 * phi X a := ev_zero _ _
  have hDlow : 19 / 10 * (δ₁ * n) ≤ ev (freq A) (phi X) 0 := by
    rw [hD]
    have h1 : ∑ a ∈ freq A', 2 * phi X a ≤ ∑ a ∈ freq A, 2 * phi X a :=
      sum_le_sum_of_subset_of_nonneg hfreq fun a _ _ => by
        have := phi_nonneg X a
        linarith
    have h2 := sum_le_sum (s := freq A') (f := fun _ => 2 * (1 - ε)) (g := fun a => 2 * phi X a)
      fun a ha => by linarith [hX1 a ha]
    rw [sum_const, card_freq, nsmul_eq_mul] at h2
    have h3 : δ₁ * n ≤ #A' := (mul_le_mul_of_nonneg_right hδδ (by linarith)).trans hδA
    have h4 : ε ≤ 1 / 3000 := by
      rw [hε]
      linarith
    nlinarith
  have hδn : 0 < δ₁ * n := by positivity
  have hV : ∑ a ∈ freq A, 2 * phi X a * (1 - phi X a) ≤ 1 / 1152 * ev (freq A) (phi X) 0 := by
    refine hX2.trans ?_
    have e : 5 / 2 * ε * n = 1 / 1200 * (δ₁ * n) := by
      rw [hε]
      ring
    rw [e]
    linarith
  have hcore := (smoothing_ker (freq A) hXne).core hpos (fun a _ => phi_nonneg X a)
    (fun a _ => phi_le_one X a) hfloor (η := 1 / 1152) (by norm_num) hV
  have hs : Real.sqrt (2 * (1 / 1152)) = 1 / 24 := by
    rw [show (2 * (1 / 1152) : ℝ) = (1 / 24) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  set y : ℝ := n ^ (1 / 3 : ℝ) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy3 : y ^ 3 = n := cbrt_pow (by linarith)
  have hy2 : y ^ 2 ≤ n := by
    have h2 : (y ^ 2) ^ 3 ≤ n ^ 3 := by
      calc (y ^ 2) ^ 3 = (y ^ 3) ^ 2 := by ring
        _ = n ^ 2 := by rw [hy3]
        _ ≤ n ^ 3 := pow_le_pow_right₀ hn1 (by norm_num)
    exact le_of_pow_le_pow_left₀ (by norm_num) (by linarith) h2
  have hcc : 8 * C * c ^ 3 ≤ (δ₁ / 60) ^ 2 := by
    have h1 : c ≤ 1 := by linarith
    have h2 : c ^ 3 ≤ c := by
      calc c ^ 3 = c * (c * c) := by ring
        _ ≤ c * (1 * 1) := by gcongr
        _ = c := by ring
    have h3 : (C + 1) * c ≤ δ₁ ^ 2 / 28800 := by
      rw [le_div_iff₀ (by positivity)] at hc2
      rw [le_div_iff₀ (by norm_num)]
      linarith
    nlinarith
  have hroot : Real.sqrt (#X * (2 * (c * y)) ^ 3) ≤ δ₁ / 60 * n := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc (#X : ℝ) * (2 * (c * y)) ^ 3 ≤ C * n * (2 * (c * y)) ^ 3 := by gcongr
      _ = 8 * C * c ^ 3 * n * y ^ 3 := by ring
      _ = 8 * C * c ^ 3 * n ^ 2 := by
        rw [hy3]
        ring
      _ ≤ (δ₁ / 60) ^ 2 * n ^ 2 := by gcongr
      _ = (δ₁ / 60 * n) ^ 2 := by ring
  have hsq : (2 * (c * y)) ^ 2 ≤ δ₁ / 100 * n := by
    have h1 : c ^ 2 ≤ δ₁ / 400 := by
      calc c ^ 2 = c * c := sq c
        _ ≤ δ₁ / 20 * (1 / 20) := by
          gcongr
          linarith
        _ = δ₁ / 400 := by ring
    calc (2 * (c * y)) ^ 2 = 4 * c ^ 2 * y ^ 2 := by ring
      _ ≤ 4 * (δ₁ / 400) * n := by gcongr
      _ = δ₁ / 100 * n := by ring
  rw [hs] at hcore
  nlinarith

end ChowlaDoubling
