import Mathlib

/-!
# Polynomial growth of sets of small doubling
-/

set_option autoImplicit false

open Finset
open scoped Pointwise

namespace ChowlaDoubling

/-- The sums of `j` elements of a set are combinations with coefficients at most `j`. -/
theorem mem_nsmul_coeff (X : Finset ℤ) (j : ℕ) : ∀ y ∈ j • X, ∃ c : ℤ → ℕ, (∀ x, c x ≤ j) ∧
    y = ∑ x ∈ X, (c x : ℤ) * x := by
  induction j with
  | zero =>
    intro y hy
    rw [zero_nsmul, mem_zero] at hy
    exact ⟨0, fun _ => le_refl _, by simp [hy]⟩
  | succ j ih =>
    intro y hy
    rw [succ_nsmul] at hy
    obtain ⟨y', hy', x₀, hx₀, rfl⟩ := mem_add.1 hy
    obtain ⟨c, hc, rfl⟩ := ih y' hy'
    refine ⟨fun x => c x + if x = x₀ then 1 else 0, fun x => ?_, ?_⟩
    · have := hc x
      dsimp only
      split_ifs <;> omega
    · push_cast
      simp_rw [add_mul, sum_add_distrib]
      congr 1
      simp [hx₀]

/-- The number of sums of `j` elements of a set. -/
theorem card_nsmul_le (X : Finset ℤ) (j : ℕ) : #(j • X) ≤ (j + 1) ^ #X := by
  have hsub : j • X ⊆ (X.pi fun _ => range (j + 1)).image
      fun c => ∑ x ∈ X.attach, (c x.1 x.2 : ℤ) * x.1 := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := mem_nsmul_coeff X j y hy
    refine mem_image.2 ⟨fun x _ => c x, ?_, ?_⟩
    · rw [mem_pi]
      intro x _
      rw [mem_range]
      have := hc x
      omega
    · exact sum_attach X fun x => (c x : ℤ) * x
  refine (card_le_card hsub).trans (card_image_le.trans (le_of_eq ?_))
  rw [card_pi]
  simp

/-- The difference set of a set of small doubling grows polynomially. -/
theorem exists_growth {A₀ : Finset ℤ} (hA : A₀.Nonempty) {K : ℝ}
    (hK : (#(A₀ + A₀) : ℝ) ≤ K * #A₀) :
    (#(A₀ - A₀) : ℝ) ≤ K ^ 2 * #A₀ ∧ ∃ p : ℕ, (p : ℝ) ≤ K ^ 5 ∧
      ∀ j : ℕ, #((j + 1) • (A₀ - A₀)) ≤ (j + 1) ^ p * #(A₀ - A₀) := by
  have h0 : (0 : ℝ) < #A₀ := by exact_mod_cast hA.card_pos
  have hq : (((#(A₀ + A₀) : ℚ≥0) / #A₀ : ℚ≥0) : ℝ) ≤ K := by
    push_cast
    rw [div_le_iff₀ h0]
    exact hK
  have hq0 : (0 : ℝ) ≤ (((#(A₀ + A₀) : ℚ≥0) / #A₀ : ℚ≥0) : ℝ) := by positivity
  have hpr : ∀ m n : ℕ, (#(m • A₀ - n • A₀) : ℝ) ≤ K ^ (m + n) * #A₀ := by
    intro m n
    have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA A₀ m n
    have h' : ((#(m • A₀ - n • A₀) : ℚ≥0) : ℝ) ≤
        ((((#(A₀ + A₀) : ℚ≥0) / #A₀ : ℚ≥0) ^ (m + n) * #A₀ : ℚ≥0) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    refine h'.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ h0.le
    push_cast at hq hq0
    exact pow_le_pow_left₀ hq0 hq _
  refine ⟨by simpa using hpr 1 1, ?_⟩
  set D := A₀ - A₀ with hD
  have h5 : (#(D + D + A₀) : ℝ) ≤ K ^ 5 * #A₀ := by
    have e : D + D + A₀ = 3 • A₀ - 2 • A₀ := by
      rw [hD, sub_eq_add_neg, sub_eq_add_neg, ← neg_nsmul, two_nsmul, succ_nsmul, two_nsmul]
      ac_rfl
    rw [e]
    exact hpr 3 2
  obtain ⟨X, -, hXc, hX⟩ := ruzsa_covering_add hA h5
  refine ⟨#X, hXc, fun j => ?_⟩
  have hcov : ∀ j : ℕ, (j + 1) • D ⊆ j • X + D := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc (j + 1 + 1) • D = (j + 1) • D + D := succ_nsmul D (j + 1)
        _ ⊆ j • X + D + D := add_subset_add_right ih
        _ = j • X + (D + D) := add_assoc _ _ _
        _ ⊆ j • X + (X + D) := add_subset_add_left hX
        _ = (j + 1) • X + D := by rw [succ_nsmul, add_assoc]
  calc #((j + 1) • D) ≤ #(j • X + D) := card_le_card (hcov j)
    _ ≤ #(j • X) * #D := card_add_le
    _ ≤ (j + 1) ^ #X * #D := Nat.mul_le_mul_right _ (card_nsmul_le X j)

end ChowlaDoubling
