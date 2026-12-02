import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace BigMatchHorizons

/-- Unconditional stopping mass through the first n rounds, indexed from zero. -/
def mass (p : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, p i

/-- Probability of reaching round i with no preceding stop. -/
def survival (p : ℕ → ℝ) (i : ℕ) : ℝ := 1 - mass p i

/-- The coefficient of the continuation sign in the expected total reward. -/
def coefficient (p : ℕ → ℝ) (n i : ℕ) : ℝ :=
  survival p i - ((n : ℝ) - i + 1) * p i

def feasible (p : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ i < n, 0 ≤ p i) ∧ mass p n ≤ 1

/-- The total payoff if stopping occurs at i, with sign x i given by the
    payoff on continuation at that round. -/
def stoppedPayoff (n : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  mass x i - ((n : ℝ) - i) * x i

def expectedTotal (p : ℕ → ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range n, p i * stoppedPayoff n x i) + survival p n * mass x n

noncomputable def loss (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ range n, |coefficient p n i|) / n

theorem mass_succ (p : ℕ → ℝ) (n : ℕ) :
    mass p (n + 1) = mass p n + p n := by
  exact sum_range_succ p n

theorem survival_succ (p : ℕ → ℝ) (n : ℕ) :
    survival p (n + 1) = survival p n - p n := by
  unfold survival
  rw [mass_succ]
  ring

theorem mass_mono {p : ℕ → ℝ} {n m : ℕ} (h : n ≤ m)
    (hp : ∀ i < m, 0 ≤ p i) : mass p n ≤ mass p m := by
  apply sum_le_sum_of_subset_of_nonneg (range_mono h)
  intro i hi _
  exact hp i (mem_range.mp hi)

theorem feasible_prefix {p : ℕ → ℝ} {n m : ℕ} (h : n ≤ m)
    (hp : feasible p m) : feasible p n :=
  ⟨fun i hi => hp.1 i (hi.trans_le h), (mass_mono h hp.1).trans hp.2⟩

theorem survival_nonneg {p : ℕ → ℝ} {i n : ℕ} (h : i ≤ n)
    (hp : feasible p n) : 0 ≤ survival p i :=
  sub_nonneg.mpr (feasible_prefix h hp).2

theorem mass_nonneg {p : ℕ → ℝ} {n : ℕ} (hp : feasible p n) :
    0 ≤ mass p n :=
  sum_nonneg fun i hi => hp.1 i (mem_range.mp hi)

theorem loss_nonneg (p : ℕ → ℝ) (n : ℕ) : 0 ≤ loss p n :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)

theorem expectedTotal_succ (p : ℕ → ℝ) (n : ℕ) (x : ℕ → ℝ) :
    expectedTotal p (n + 1) x =
      expectedTotal p n x - (∑ i ∈ range n, p i * x i) +
      (survival p n - 2 * p n) * x n := by
  unfold expectedTotal
  rw [sum_range_succ, survival_succ, mass_succ]
  have h (i : ℕ) : p i * stoppedPayoff (n + 1) x i =
      p i * stoppedPayoff n x i - p i * x i := by
    simp only [stoppedPayoff, Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [h, sum_sub_distrib]
  simp only [stoppedPayoff]
  ring

theorem expectedTotal_eq (p : ℕ → ℝ) (n : ℕ) (x : ℕ → ℝ) :
    expectedTotal p n x = ∑ i ∈ range n, coefficient p n i * x i := by
  induction n with
  | zero => simp [expectedTotal, mass]
  | succ n ih =>
    rw [expectedTotal_succ, ih, sum_range_succ]
    have h (i : ℕ) : coefficient p (n + 1) i * x i =
        coefficient p n i * x i - p i * x i := by
      simp only [coefficient, Nat.cast_add, Nat.cast_one]
      ring
    congr 1
    · rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => (h i).symm
    · simp only [coefficient, Nat.cast_succ]
      ring

noncomputable def adverseSign (a : ℝ) : ℝ := if 0 ≤ a then -1 else 1

theorem adverseSign_mem (a : ℝ) : adverseSign a = -1 ∨ adverseSign a = 1 := by
  unfold adverseSign
  split <;> simp

theorem adverseSign_mul (a : ℝ) : a * adverseSign a = -|a| := by
  unfold adverseSign
  split_ifs with h
  · rw [abs_of_nonneg h]
    ring
  · rw [abs_of_nonpos (le_of_not_ge h)]
    ring

theorem minimum_expectedTotal (p : ℕ → ℝ) (n : ℕ) :
    IsLeast {v | ∃ x : ℕ → ℝ, (∀ i, x i = -1 ∨ x i = 1) ∧
      v = expectedTotal p n x} (-(∑ i ∈ range n, |coefficient p n i|)) := by
  refine ⟨⟨fun i => adverseSign (coefficient p n i), fun _ => adverseSign_mem _, ?_⟩, ?_⟩
  · rw [expectedTotal_eq, ← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => (adverseSign_mul _).symm
  · rintro v ⟨x, hx, rfl⟩
    rw [expectedTotal_eq, ← sum_neg_distrib]
    apply sum_le_sum
    intro i _
    rcases hx i with hi | hi
    · rw [hi, mul_neg_one]
      exact neg_le_neg (le_abs_self _)
    · rw [hi, mul_one]
      exact neg_abs_le _

/-- Conditional stopping probability compatible with the given unconditional masses. -/
noncomputable def hazard (p : ℕ → ℝ) (i : ℕ) : ℝ :=
  if survival p i = 0 then 0 else p i / survival p i

theorem hazard_realizes {p : ℕ → ℝ} {n i : ℕ} (hp : feasible p n) (hi : i < n) :
    0 ≤ hazard p i ∧ hazard p i ≤ 1 ∧
      survival p i * hazard p i = p i ∧
      survival p i * (1 - hazard p i) = survival p (i + 1) := by
  have hs := survival_nonneg hi.le hp
  have hnext := survival_nonneg (Nat.succ_le_of_lt hi) hp
  rw [survival_succ] at hnext ⊢
  have hpi := hp.1 i hi
  unfold hazard
  split_ifs with hz
  · have hzero : p i = 0 := by linarith
    simp [hz, hzero]
  · have hs' := lt_of_le_of_ne hs (Ne.symm hz)
    have hprod : survival p i * (p i / survival p i) = p i := by
      field_simp
    refine ⟨div_nonneg hpi hs, (div_le_one hs').mpr (sub_nonneg.mp hnext), hprod, ?_⟩
    rw [mul_sub, mul_one, hprod]

end BigMatchHorizons
