import Mathlib

set_option autoImplicit false

/-!
# Theorem 10 of the note (divided-difference exclusion), the core

Partial fractions over a finite set `S` of natural nodes:
`∑ x ∈ S, 1 / ((z - x) * ∏ y ∈ S.erase x, (x - y)) = 1 / ∏ y ∈ S, (z - y)` and the squared version.
At `z = 0` they give the divided differences of `1/x` and `1/x^2`. The core lemma: integers `k x`
with `x^2 * k x = B + x - s x`, `0 ≤ s x ≤ h`, cannot exist when the perturbation is smaller than
the main term and the common denominator times twice the main term is at most one.
-/

namespace HarmonicComparable

open Finset

theorem prod_erase_ne_zero (S : Finset ℕ) (x : ℕ) :
    ∏ y ∈ S.erase x, ((x : ℚ) - y) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro y hy
  have hxy : y ≠ x := Finset.ne_of_mem_erase hy
  intro h
  exact hxy (by exact_mod_cast (sub_eq_zero.1 h).symm)

theorem pf1 (S : Finset ℕ) (hS : S.Nonempty) :
    ∀ z : ℚ, (∀ y ∈ S, (y : ℚ) ≠ z) →
      ∑ x ∈ S, 1 / ((z - x) * ∏ y ∈ S.erase x, ((x : ℚ) - y)) = 1 / ∏ y ∈ S, (z - y) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    intro z _
    simp
  | cons a S ha hS ih =>
    intro z hz
    rw [Finset.cons_eq_insert] at hz ⊢
    have hza : z - a ≠ 0 := sub_ne_zero.2 (hz a (Finset.mem_insert_self a S)).symm
    have hzS : ∀ y ∈ S, (y : ℚ) ≠ z := fun y hy => hz y (Finset.mem_insert_of_mem hy)
    have haS : ∀ y ∈ S, (y : ℚ) ≠ (a : ℚ) := by
      intro y hy h
      exact ha (by rw [← (Nat.cast_injective h : y = a)]; exact hy)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.erase_insert ha]
    have hterm : ∀ x ∈ S, 1 / ((z - x) * ∏ y ∈ (insert a S).erase x, ((x : ℚ) - y))
        = (1 / (z - a)) * (1 / ((z - x) * ∏ y ∈ S.erase x, ((x : ℚ) - y)))
          - (1 / (z - a)) * (1 / ((a - x) * ∏ y ∈ S.erase x, ((x : ℚ) - y))) := by
      intro x hx
      have hax : a ≠ x := fun h => ha (h ▸ hx)
      rw [Finset.erase_insert_of_ne hax,
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      have hzx : z - x ≠ 0 := sub_ne_zero.2 (hzS x hx).symm
      have hxa : (x : ℚ) - a ≠ 0 := sub_ne_zero.2 (haS x hx)
      have hax' : (a : ℚ) - x ≠ 0 := sub_ne_zero.2 (fun h => hxa (by rw [h]; ring))
      have hP := prod_erase_ne_zero S x
      field_simp
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ih z hzS, ih (a : ℚ) haS]
    have hPa : ∏ y ∈ S, ((a : ℚ) - y) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro y hy h
      exact haS y hy (sub_eq_zero.1 h).symm
    have hPz : ∏ y ∈ S, (z - y) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro y hy h
      exact hzS y hy (sub_eq_zero.1 h).symm
    field_simp
    ring

theorem pf2 (S : Finset ℕ) (hS : S.Nonempty) :
    ∀ z : ℚ, (∀ y ∈ S, (y : ℚ) ≠ z) →
      ∑ x ∈ S, 1 / ((z - x) ^ 2 * ∏ y ∈ S.erase x, ((x : ℚ) - y))
        = (∑ y ∈ S, 1 / (z - y)) / ∏ y ∈ S, (z - y) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    intro z hz
    have hza : z - a ≠ 0 := sub_ne_zero.2 (hz a (Finset.mem_singleton_self a)).symm
    simp
    field_simp
  | cons a S ha hS ih =>
    intro z hz
    rw [Finset.cons_eq_insert] at hz ⊢
    have hza : z - a ≠ 0 := sub_ne_zero.2 (hz a (Finset.mem_insert_self a S)).symm
    have hzS : ∀ y ∈ S, (y : ℚ) ≠ z := fun y hy => hz y (Finset.mem_insert_of_mem hy)
    have haS : ∀ y ∈ S, (y : ℚ) ≠ (a : ℚ) := by
      intro y hy h
      exact ha (by rw [← (Nat.cast_injective h : y = a)]; exact hy)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.erase_insert ha, Finset.sum_insert ha]
    have hterm : ∀ x ∈ S, 1 / ((z - x) ^ 2 * ∏ y ∈ (insert a S).erase x, ((x : ℚ) - y))
        = (1 / (z - a)) * (1 / ((z - x) ^ 2 * ∏ y ∈ S.erase x, ((x : ℚ) - y)))
          + (1 / (z - a) ^ 2) * (1 / ((z - x) * ∏ y ∈ S.erase x, ((x : ℚ) - y)))
          - (1 / (z - a) ^ 2) * (1 / ((a - x) * ∏ y ∈ S.erase x, ((x : ℚ) - y))) := by
      intro x hx
      have hax : a ≠ x := fun h => ha (h ▸ hx)
      rw [Finset.erase_insert_of_ne hax,
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      have hzx : z - x ≠ 0 := sub_ne_zero.2 (hzS x hx).symm
      have hxa : (x : ℚ) - a ≠ 0 := sub_ne_zero.2 (haS x hx)
      have hax' : (a : ℚ) - x ≠ 0 := sub_ne_zero.2 (fun h => hxa (by rw [h]; ring))
      have hP := prod_erase_ne_zero S x
      field_simp
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ih z hzS, pf1 S hS z hzS,
      pf1 S hS (a : ℚ) haS]
    have hPa : ∏ y ∈ S, ((a : ℚ) - y) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro y hy h
      exact haS y hy (sub_eq_zero.1 h).symm
    have hPz : ∏ y ∈ S, (z - y) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro y hy h
      exact hzS y hy (sub_eq_zero.1 h).symm
    field_simp
    ring

/-- The divided difference of `x ↦ B/x^2 + 1/x` over `S` (at nodes in `ℕ`, all positive). -/
theorem dd_phi (S : Finset ℕ) (hS : S.Nonempty) (hpos : ∀ x ∈ S, 0 < x) (B : ℚ) :
    ∑ x ∈ S, (B / (x : ℚ) ^ 2 + 1 / x) / ∏ y ∈ S.erase x, ((x : ℚ) - y)
      = -(B * ∑ y ∈ S, (1 : ℚ) / y + 1) / ∏ y ∈ S, (0 - (y : ℚ)) := by
  have h0 : ∀ y ∈ S, (y : ℚ) ≠ 0 := fun y hy => by exact_mod_cast (hpos y hy).ne'
  have e1 := pf1 S hS 0 h0
  have e2 := pf2 S hS 0 h0
  have hP : ∏ y ∈ S, (0 - (y : ℚ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro y hy; rw [zero_sub, neg_ne_zero]; exact h0 y hy
  have hsplit : ∀ x ∈ S, (B / (x : ℚ) ^ 2 + 1 / x) / ∏ y ∈ S.erase x, ((x : ℚ) - y)
      = B * (1 / ((0 - x) ^ 2 * ∏ y ∈ S.erase x, ((x : ℚ) - y)))
        - 1 / ((0 - x) * ∏ y ∈ S.erase x, ((x : ℚ) - y)) := by
    intro x hx
    have := h0 x hx
    have hc := prod_erase_ne_zero S x
    field_simp
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, e1, e2]
  have hsum : ∑ y ∈ S, 1 / (0 - (y : ℚ)) = -∑ y ∈ S, (1 : ℚ) / y := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [zero_sub, div_neg]
  rw [hsum]
  field_simp
  ring

theorem abs_prod_neg (S : Finset ℕ) : |∏ y ∈ S, (0 - (y : ℚ))| = ∏ y ∈ S, (y : ℚ) := by
  rw [Finset.abs_prod]
  refine Finset.prod_congr rfl fun y _ => ?_
  rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg y)]

/-- Theorem 10, core form. -/
theorem dd_core (S : Finset ℕ) (hS : S.Nonempty) (hpos : ∀ x ∈ S, 0 < x) (B h : ℕ)
    (k s : ℕ → ℤ)
    (hk : ∀ x ∈ S, ((x : ℚ)) ^ 2 * k x = B + x - s x) (hs : ∀ x ∈ S, 0 ≤ s x ∧ s x ≤ h)
    (hL : ∑ x ∈ S, (h : ℚ) / ((x : ℚ) ^ 2 * |∏ y ∈ S.erase x, ((x : ℚ) - y)|)
      < ((B : ℚ) * ∑ y ∈ S, (1 : ℚ) / y + 1) / ∏ y ∈ S, (y : ℚ))
    (hU : 2 * |∏ x ∈ S, ∏ y ∈ S.erase x, ((x : ℚ) - y)|
      * (((B : ℚ) * ∑ y ∈ S, (1 : ℚ) / y + 1) / ∏ y ∈ S, (y : ℚ)) ≤ 1) : False := by
  set c : ℕ → ℚ := fun x => ∏ y ∈ S.erase x, ((x : ℚ) - y) with hc
  set M : ℚ := ((B : ℚ) * ∑ y ∈ S, (1 : ℚ) / y + 1) / ∏ y ∈ S, (y : ℚ) with hM
  set A : ℚ := ∑ x ∈ S, ((B : ℚ) / (x : ℚ) ^ 2 + 1 / x) / c x with hA
  set E : ℚ := ∑ x ∈ S, ((s x : ℚ) / (x : ℚ) ^ 2) / c x with hE
  have h0 : ∀ x ∈ S, (x : ℚ) ≠ 0 := fun x hx => by exact_mod_cast (hpos x hx).ne'
  have hc0 : ∀ x, c x ≠ 0 := fun x => prod_erase_ne_zero S x
  -- the main term
  have hAabs : |A| = M := by
    rw [hA, dd_phi S hS hpos, abs_div, abs_neg, abs_prod_neg]
    rw [abs_of_nonneg]
    have : (0 : ℚ) ≤ ∑ y ∈ S, (1 : ℚ) / y := Finset.sum_nonneg fun y _ => by positivity
    positivity
  -- the perturbation
  have hEabs : |E| < M := by
    refine lt_of_le_of_lt ?_ hL
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    obtain ⟨hs0, hs1⟩ := hs x hx
    have hx2 : (0 : ℚ) < (x : ℚ) ^ 2 := by have := h0 x hx; positivity
    have hcx : (0 : ℚ) < |c x| := abs_pos.2 (hc0 x)
    rw [abs_div, abs_div, abs_of_nonneg (by exact_mod_cast hs0 : (0 : ℚ) ≤ s x),
      abs_of_pos hx2, div_div]
    have : (s x : ℚ) ≤ h := by exact_mod_cast hs1
    gcongr
  -- the integer
  set N : ℚ := ∏ x ∈ S, c x with hN
  have hkx : ∀ x ∈ S, (k x : ℚ) / c x = ((B : ℚ) / (x : ℚ) ^ 2 + 1 / x) / c x
      - ((s x : ℚ) / (x : ℚ) ^ 2) / c x := by
    intro x hx
    have hkx' := hk x hx
    have hx := h0 x hx
    have := hc0 x
    field_simp
    linear_combination hkx'
  have hsumk : ∑ x ∈ S, (k x : ℚ) / c x = A - E := by
    rw [hA, hE, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hkx
  set Z : ℤ := ∑ x ∈ S, k x * ∏ x' ∈ S.erase x, ∏ y ∈ S.erase x', ((x' : ℤ) - y) with hZ
  have hZq : (Z : ℚ) = N * (A - E) := by
    rw [← hsumk, hZ, hN, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.mul_prod_erase S c hx]
    have := hc0 x
    field_simp
    rfl
  have hAE : A - E ≠ 0 := by
    intro h
    have : |A| = |E| := by rw [sub_eq_zero.1 h]
    linarith
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => hc0 x
  have hZ0 : Z ≠ 0 := by
    intro h
    have : (Z : ℚ) = 0 := by exact_mod_cast h
    rw [hZq] at this
    exact (mul_ne_zero hN0 hAE) this
  have hZ1 : (1 : ℚ) ≤ |(Z : ℚ)| := by
    have : (1 : ℤ) ≤ |Z| := Int.one_le_abs hZ0
    exact_mod_cast this
  have hNabs : |N| = |∏ x ∈ S, ∏ y ∈ S.erase x, ((x : ℚ) - y)| := rfl
  have hlt : |(Z : ℚ)| < 1 := by
    rw [hZq, abs_mul]
    have hNpos : 0 < |N| := abs_pos.2 hN0
    calc |N| * |A - E| ≤ |N| * (|A| + |E|) := by gcongr; exact abs_sub _ _
      _ < |N| * (M + M) := by rw [hAabs]; gcongr
      _ = 2 * |N| * M := by ring
      _ ≤ 1 := hU
  linarith

end HarmonicComparable
