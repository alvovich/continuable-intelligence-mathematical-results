import Mathlib

/-!
# Counting integers of an interval in, and outside, given residue classes
-/

set_option autoImplicit false

namespace GaussianLine

open Finset

/-- Two congruences with coprime moduli are one congruence. -/
theorem crt {m p : ℕ} (h : Nat.Coprime p m) (r s : ℤ) :
    ∃ r' : ℤ, ∀ x : ℤ, (x ≡ r [ZMOD m] ∧ x ≡ s [ZMOD p]) ↔ x ≡ r' [ZMOD (m * p : ℕ)] := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 h.symm
  refine ⟨r * (v * p) + s * (u * m), fun x => ?_⟩
  have h1 : r * (v * p) + s * (u * m) ≡ r [ZMOD m] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    exact ⟨(s - r) * u, by linear_combination r * huv⟩
  have h2 : r * (v * p) + s * (u * m) ≡ s [ZMOD p] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    exact ⟨(r - s) * v, by linear_combination s * huv⟩
  push_cast
  rw [← Int.modEq_and_modEq_iff_modEq_mul (by simpa using h.symm)]
  exact ⟨fun ⟨a, b⟩ => ⟨a.trans h1.symm, b.trans h2.symm⟩,
    fun ⟨a, b⟩ => ⟨a.trans h1, b.trans h2⟩⟩

/-- One residue class in an interval. -/
theorem card_class (N : ℕ) {m : ℕ} (hm : 0 < m) (r : ℤ) :
    |(#{y ∈ Ico (0 : ℤ) N | y ≡ r [ZMOD m]} : ℝ) - N / m| ≤ 1 := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have h := Int.Ico_filter_modEq_card (0 : ℤ) (N : ℤ) hm' r
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set a : ℚ := ((N : ℤ) - r : ℚ) / ((m : ℤ) : ℚ) with ha
  set b : ℚ := (((0 : ℤ) : ℚ) - r) / ((m : ℤ) : ℚ) with hb
  have hab : a - b = N / m := by
    rw [ha, hb]
    push_cast
    ring
  have hab0 : (0 : ℚ) ≤ a - b := by rw [hab]; positivity
  have h1 := Int.le_ceil a
  have h2 := Int.ceil_lt_add_one a
  have h3 := Int.le_ceil b
  have h4 := Int.ceil_lt_add_one b
  have hge : ⌈b⌉ ≤ ⌈a⌉ := Int.ceil_le_ceil (by linarith)
  rw [max_eq_left (by linarith)] at h
  have h5 : |((⌈a⌉ - ⌈b⌉ : ℤ) : ℚ) - N / m| ≤ 1 := by
    rw [← hab, abs_le]
    push_cast
    constructor <;> linarith
  have h6 : ((#{y ∈ Ico (0 : ℤ) N | y ≡ r [ZMOD m]} : ℤ) : ℚ) = ((⌈a⌉ - ⌈b⌉ : ℤ) : ℚ) := by
    rw [h]
  rw [← h6] at h5
  have h7 : ((|((#{y ∈ Ico (0 : ℤ) N | y ≡ r [ZMOD m]} : ℤ) : ℚ) - N / m| : ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast h5
  simpa using h7

/-- Legendre's sieve: integers of a class avoiding one class for every prime of `T`. -/
theorem sieve (N : ℕ) (s : ℕ → ℤ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∀ (m : ℕ) (r : ℤ), 0 < m → (∀ p ∈ T, Nat.Coprime p m) →
      |(#{y ∈ Ico (0 : ℤ) N | y ≡ r [ZMOD m] ∧ ∀ p ∈ T, ¬ y ≡ s p [ZMOD p]} : ℝ)
        - N / m * ∏ p ∈ T, (1 - 1 / (p : ℝ))| ≤ 2 ^ #T := by
  induction T using Finset.induction_on with
  | empty =>
    intro m r hm _
    simpa using card_class N hm r
  | insert p T hp ih =>
    intro m r hm hco
    have hpp : p.Prime := hT p (mem_insert_self _ _)
    have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (mem_insert_of_mem hq)
    have hco' : ∀ q ∈ T, Nat.Coprime q m := fun q hq => hco q (mem_insert_of_mem hq)
    obtain ⟨r', hr'⟩ := crt (hco p (mem_insert_self _ _)) r (s p)
    have h1 := ih hT' m r hm hco'
    have h2 := ih hT' (m * p) r' (Nat.mul_pos hm hpp.pos) (fun q hq =>
      Nat.Coprime.mul_right (hco' q hq) ((Nat.coprime_primes (hT' q hq) hpp).2
        (fun h => hp (h ▸ hq))))
    set F : Finset ℤ := {y ∈ Ico (0 : ℤ) N | y ≡ r [ZMOD m] ∧ ∀ p ∈ T, ¬ y ≡ s p [ZMOD p]}
      with hF
    have e1 : ({y ∈ Ico (0 : ℤ) N | y ≡ r' [ZMOD (m * p : ℕ)] ∧ ∀ p ∈ T, ¬ y ≡ s p [ZMOD p]} :
        Finset ℤ) = {y ∈ F | y ≡ s p [ZMOD p]} := by
      ext y
      simp only [hF, mem_filter, ← hr' y]
      tauto
    have e2 : ({y ∈ Ico (0 : ℤ) N | y ≡ r [ZMOD m] ∧ ∀ q ∈ insert p T, ¬ y ≡ s q [ZMOD q]} :
        Finset ℤ) = {y ∈ F | ¬ y ≡ s p [ZMOD p]} := by
      ext y
      simp only [hF, mem_filter, forall_mem_insert]
      tauto
    rw [e1] at h2
    rw [e2, prod_insert hp, card_insert_of_notMem hp]
    have h3 : (#{y ∈ F | y ≡ s p [ZMOD p]} : ℝ) + #{y ∈ F | ¬ y ≡ s p [ZMOD p]} = #F := by
      exact_mod_cast card_filter_add_card_filter_not (s := F) (fun y => y ≡ s p [ZMOD p])
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have e3 : (#{y ∈ F | ¬ y ≡ s p [ZMOD p]} : ℝ)
        - N / m * ((1 - 1 / (p : ℝ)) * ∏ q ∈ T, (1 - 1 / (q : ℝ)))
        = ((#F : ℝ) - N / m * ∏ q ∈ T, (1 - 1 / (q : ℝ)))
          - ((#{y ∈ F | y ≡ s p [ZMOD p]} : ℝ)
            - N / (m * p : ℕ) * ∏ q ∈ T, (1 - 1 / (q : ℝ))) := by
      rw [← h3]
      push_cast
      field_simp
      ring
    rw [e3, pow_succ]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith

/-- The number `x` lies in one of the marked classes modulo `p`. -/
def Marked (R : ℕ → Finset ℤ) (p : ℕ) (x : ℤ) : Prop := ∃ r ∈ R p, x ≡ r [ZMOD p]

open Classical in
/-- Integers of a class which lie in marked classes for every prime of `D`. -/
theorem card_marked (N : ℕ) (R : ℕ → Finset ℤ) (c : ℕ → ℕ) (hR : ∀ p, #(R p) ≤ c p)
    (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) :
    ∀ (m : ℕ) (r : ℤ), 0 < m → (∀ p ∈ D, Nat.Coprime p m) →
      (#{x ∈ Ico (0 : ℤ) N | x ≡ r [ZMOD m] ∧ ∀ p ∈ D, Marked R p x} : ℝ)
        ≤ (∏ p ∈ D, (c p : ℝ)) * (N / m * ∏ p ∈ D, (1 / (p : ℝ)) + 1) := by
  induction D using Finset.induction_on with
  | empty =>
    intro m r hm _
    have := (abs_le.1 (card_class N hm r)).2
    simp only [notMem_empty, false_imp_iff, implies_true, and_true, prod_empty, mul_one, one_mul]
    linarith
  | insert p D hp ih =>
    intro m r hm hco
    have hpp : p.Prime := hD p (mem_insert_self _ _)
    have hD' : ∀ q ∈ D, q.Prime := fun q hq => hD q (mem_insert_of_mem hq)
    have hco' : ∀ q ∈ D, Nat.Coprime q m := fun q hq => hco q (mem_insert_of_mem hq)
    have hstep : ∀ ρ ∈ R p,
        (#{x ∈ Ico (0 : ℤ) N | (x ≡ r [ZMOD m] ∧ x ≡ ρ [ZMOD p]) ∧ ∀ p ∈ D, Marked R p x} : ℝ)
        ≤ (∏ p ∈ D, (c p : ℝ)) * (N / (m * p : ℕ) * ∏ p ∈ D, (1 / (p : ℝ)) + 1) := by
      intro ρ _
      obtain ⟨r', hr'⟩ := crt (hco p (mem_insert_self _ _)) r ρ
      have h2 := ih hD' (m * p) r' (Nat.mul_pos hm hpp.pos) (fun q hq =>
        Nat.Coprime.mul_right (hco' q hq) ((Nat.coprime_primes (hD' q hq) hpp).2
          (fun h => hp (h ▸ hq))))
      simpa only [hr'] using h2
    have hsub : ({x ∈ Ico (0 : ℤ) N | x ≡ r [ZMOD m] ∧ ∀ q ∈ insert p D, Marked R q x} :
        Finset ℤ) ⊆ (R p).biUnion fun ρ =>
          {x ∈ Ico (0 : ℤ) N | (x ≡ r [ZMOD m] ∧ x ≡ ρ [ZMOD p]) ∧ ∀ p ∈ D, Marked R p x} := by
      intro x hx
      simp only [mem_filter, forall_mem_insert] at hx
      obtain ⟨hx0, hxr, ⟨ρ, hρ, hxρ⟩, hxD⟩ := hx
      exact mem_biUnion.2 ⟨ρ, hρ, mem_filter.2 ⟨hx0, ⟨hxr, hxρ⟩, hxD⟩⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hnn : (0 : ℝ) ≤
        (∏ p ∈ D, (c p : ℝ)) * (N / (m * p : ℕ) * ∏ p ∈ D, (1 / (p : ℝ)) + 1) := by positivity
    calc (#{x ∈ Ico (0 : ℤ) N | x ≡ r [ZMOD m] ∧ ∀ q ∈ insert p D, Marked R q x} : ℝ)
        ≤ ∑ ρ ∈ R p, (#{x ∈ Ico (0 : ℤ) N |
            (x ≡ r [ZMOD m] ∧ x ≡ ρ [ZMOD p]) ∧ ∀ p ∈ D, Marked R p x} : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ ρ ∈ R p, (∏ p ∈ D, (c p : ℝ))
            * (N / (m * p : ℕ) * ∏ p ∈ D, (1 / (p : ℝ)) + 1) := sum_le_sum hstep
      _ ≤ c p * ((∏ p ∈ D, (c p : ℝ))
            * (N / (m * p : ℕ) * ∏ p ∈ D, (1 / (p : ℝ)) + 1)) := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hR p) hnn
      _ = _ := by
          rw [prod_insert hp, prod_insert hp]
          push_cast
          field_simp

end GaussianLine
