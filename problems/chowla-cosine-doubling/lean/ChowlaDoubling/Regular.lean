import ChowlaDoubling.Kernel
import ChowlaDoubling.Growth

/-!
# A regular scale

For a symmetric set `D` of polynomial growth there is a multiple `s • D` whose smoothing weights on
a given set are almost all close to zero or to one.
-/

set_option autoImplicit false

open Finset
open scoped Pointwise

namespace ChowlaDoubling

/-- The multiples of a set which contains zero increase. -/
theorem nsmul_mono {D : Finset ℤ} (h0 : 0 ∈ D) {r s : ℕ} (h : r ≤ s) : r • D ⊆ s • D :=
  nsmul_subset_nsmul_right h0 h

/-- If adding `k` almost preserves a multiple of `D`, the smoothing weight at `k` is close to
one. -/
theorem phi_ge {D : Finset ℤ} (h0 : 0 ∈ D) {s r : ℕ} {ε : ℝ}
    (h : (#((s + r) • D) : ℝ) ≤ (1 + ε) * #(s • D)) {k : ℤ} (hk : k ∈ r • D) :
    1 - ε ≤ phi (s • D) k := by
  set X := s • D with hX
  have hXne : (0 : ℝ) < #X := by
    have : (0 : ℤ) ∈ X := by
      have := nsmul_mono h0 (Nat.zero_le s)
      rw [zero_nsmul] at this
      exact this (mem_zero.2 rfl)
    exact_mod_cast card_pos.2 ⟨0, this⟩
  have hsub : X ⊆ (s + r) • D := nsmul_mono h0 (Nat.le_add_right s r)
  have hcard : #{t ∈ X | ¬ t + k ∈ X} ≤ #((s + r) • D \ X) := by
    refine card_le_card_of_injOn (fun t => t + k) ?_ (fun x _ y _ hxy => add_right_cancel hxy)
    intro t ht
    have ht' := mem_filter.1 (mem_coe.1 ht)
    refine mem_coe.2 (mem_sdiff.2 ⟨?_, ht'.2⟩)
    rw [add_nsmul]
    exact add_mem_add ht'.1 hk
  rw [card_sdiff_of_subset hsub] at hcard
  have hsplit := card_filter_add_card_filter_not (s := X) (fun t => t + k ∈ X)
  have hle := card_le_card hsub
  have h1 : (#X : ℝ) - ε * #X ≤ #{t ∈ X | t + k ∈ X} := by
    have e1 : (#{t ∈ X | t + k ∈ X} : ℝ) + #{t ∈ X | ¬ t + k ∈ X} = #X := by
      exact_mod_cast hsplit
    have e2 : (#{t ∈ X | ¬ t + k ∈ X} : ℝ) ≤ #((s + r) • D) - #X := by
      have : (#{t ∈ X | ¬ t + k ∈ X} : ℝ) ≤ ((#((s + r) • D) - #X : ℕ) : ℝ) := by
        exact_mod_cast hcard
      rwa [Nat.cast_sub hle] at this
    linarith
  unfold phi
  rw [le_div_iff₀ hXne]
  linarith

/-- The smoothing weights of a multiple of `D` vanish outside the double of it. -/
theorem phi_eq_zero {D : Finset ℤ} (hneg : -D = D) {s : ℕ} {k : ℤ} (hk : k ∉ (2 * s) • D) :
    phi (s • D) k = 0 := by
  unfold phi
  rw [filter_eq_empty_iff.2 ?_]
  · simp
  · intro t ht htk
    apply hk
    have e : k = t + k + -t := by ring
    rw [e, two_mul, add_nsmul]
    refine add_mem_add htk ?_
    have : -t ∈ -(s • D) := neg_mem_neg ht
    rwa [← neg_nsmul, hneg] at this

/-- Polynomial growth of a set of integers. -/
def Grows (D : Finset ℤ) (p : ℕ) : Prop :=
  0 ∈ D ∧ -D = D ∧ ∀ j : ℕ, #((j + 1) • D) ≤ (j + 1) ^ p * #D

/-- An exponential exceeds a polynomial. -/
theorem exists_exp_gt (p R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ I : ℕ, ((R * (2 * I + 1) : ℕ) : ℝ) ^ p < (1 + ε) ^ I := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt p (by linarith : 1 < 1 + ε)
  have hc : (0 : ℝ) < 1 / ((3 * (R + 1) : ℝ) ^ p) := by positivity
  have hev := h.eventually (gt_mem_nhds hc)
  obtain ⟨I, hI, hI1⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨I, ?_⟩
  have hpos : (0 : ℝ) < (1 + ε) ^ I := by positivity
  rw [div_lt_div_iff₀ hpos (by positivity), one_mul, ← mul_pow] at hI
  refine lt_of_le_of_lt ?_ hI
  gcongr
  push_cast
  have h1 : (1 : ℝ) ≤ I := by exact_mod_cast hI1
  have h2 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  nlinarith

/-- A scale at which a multiple of `D` is almost stable. -/
theorem exists_stable (p R : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ R' : ℕ, ∀ D : Finset ℤ, Grows D p →
    ∀ r : ℕ, 1 ≤ r → r ≤ R → ∃ s : ℕ, r ≤ s ∧ s ≤ R' ∧
      (#((s + 2 * r) • D) : ℝ) ≤ (1 + ε) * #(s • D) := by
  obtain ⟨I, hI⟩ := exists_exp_gt p R hε
  refine ⟨R * (2 * I + 1), fun D hD r hr hrR => ?_⟩
  by_contra hcon
  push Not at hcon
  have hcon' : ∀ i : ℕ, i ≤ I →
      (1 + ε) * #((r * (2 * i + 1)) • D) < #((r * (2 * (i + 1) + 1)) • D) := by
    intro i hi
    have h1 : r ≤ r * (2 * i + 1) := Nat.le_mul_of_pos_right r (by omega)
    have h2 : r * (2 * i + 1) ≤ R * (2 * I + 1) := Nat.mul_le_mul hrR (by omega)
    have h3 := hcon _ h1 h2
    have e : r * (2 * i + 1) + 2 * r = r * (2 * (i + 1) + 1) := by ring
    rwa [e] at h3
  have hstep : ∀ i : ℕ, i ≤ I → (1 + ε) ^ i * #D ≤ #((r * (2 * i + 1)) • D) := by
    intro i
    induction i with
    | zero =>
      intro _
      have : #(1 • D) ≤ #((r * (2 * 0 + 1)) • D) :=
        card_le_card (nsmul_mono hD.1 (by omega))
      rw [one_nsmul] at this
      rw [pow_zero, one_mul]
      exact_mod_cast this
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hcon' i (by omega)
      calc (1 + ε) ^ (i + 1) * (#D : ℝ) = (1 + ε) * ((1 + ε) ^ i * #D) := by ring
        _ ≤ (1 + ε) * #((r * (2 * i + 1)) • D) := by gcongr
        _ ≤ _ := h2.le
  have hD0 : (0 : ℝ) < #D := by exact_mod_cast card_pos.2 ⟨0, hD.1⟩
  have h1 := hstep I (le_refl I)
  have h2 : (#((r * (2 * I + 1)) • D) : ℝ) ≤ ((R * (2 * I + 1) : ℕ) : ℝ) ^ p * #D := by
    obtain ⟨j, hj⟩ : ∃ j, r * (2 * I + 1) = j + 1 :=
      ⟨r * (2 * I + 1) - 1, by
        have : 0 < r * (2 * I + 1) := Nat.mul_pos (by omega) (by omega)
        omega⟩
    have h3 := hD.2.2 j
    rw [← hj] at h3
    have h4 : (#((r * (2 * I + 1)) • D) : ℝ) ≤ ((r * (2 * I + 1) : ℕ) : ℝ) ^ p * #D := by
      exact_mod_cast h3
    refine h4.trans ?_
    gcongr
  have h3 : (1 + ε) ^ I * (#D : ℝ) ≤ ((R * (2 * I + 1) : ℕ) : ℝ) ^ p * #D := h1.trans h2
  have h4 := le_of_mul_le_mul_right h3 hD0
  linarith

/-- A stable scale at which few elements of `A` enter. -/
theorem exists_regular (p : ℕ) {ε : ℝ} (hε : 0 < ε) (t : ℕ) : ∀ R : ℕ, ∃ R' : ℕ,
    ∀ D : Finset ℤ, Grows D p → ∀ A : Finset ℤ, ∀ r : ℕ, 1 ≤ r → r ≤ R →
      (#A : ℝ) < #(A ∩ (2 * r) • D) + t * (ε * #A) → ∃ r₁ s : ℕ, 1 ≤ r₁ ∧ s ≤ R' ∧ r₁ ≤ s ∧
        (#((s + 2 * r₁) • D) : ℝ) ≤ (1 + ε) * #(s • D) ∧
        (#(A ∩ (2 * s) • D) : ℝ) ≤ #(A ∩ (2 * r₁) • D) + ε * #A := by
  induction t with
  | zero =>
    intro R
    refine ⟨0, fun D _ A r _ _ h => ?_⟩
    have : #(A ∩ (2 * r) • D) ≤ #A := card_le_card inter_subset_left
    have : (#(A ∩ (2 * r) • D) : ℝ) ≤ #A := by exact_mod_cast this
    simp only [CharP.cast_eq_zero, zero_mul, add_zero] at h
    linarith
  | succ t ih =>
    intro R
    obtain ⟨R₁, hR₁⟩ := exists_stable p R hε
    obtain ⟨R₂, hR₂⟩ := ih R₁
    refine ⟨max R₁ R₂, fun D hD A r hr hrR h => ?_⟩
    obtain ⟨s, hrs, hsR, hs⟩ := hR₁ D hD r hr hrR
    by_cases hN : (#(A ∩ (2 * s) • D) : ℝ) ≤ #(A ∩ (2 * r) • D) + ε * #A
    · exact ⟨r, s, hr, hsR.trans (le_max_left _ _), hrs, hs, hN⟩
    · push Not at hN
      obtain ⟨r₁, s₁, h1, h2, h3, h4, h5⟩ := hR₂ D hD A s (hr.trans hrs) hsR (by
        push_cast at h
        linarith)
      exact ⟨r₁, s₁, h1, h2.trans (le_max_right _ _), h3, h4, h5⟩

end ChowlaDoubling
