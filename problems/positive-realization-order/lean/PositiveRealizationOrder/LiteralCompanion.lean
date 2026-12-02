import PositiveRealizationOrder.Markov

/-! # Literal controlled companion matrices and positive recurrences -/

open Matrix
open scoped BigOperators

namespace PositiveRealizationOrder

/-- The controllable companion sends every preterminal basis vector to its successor. -/
def markovCompanion {n : ℕ} (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j.val + 1 = n then a i else if i.val = j.val + 1 then 1 else 0

/-- The input of the controllable companion is its first coordinate vector. -/
def markovInput (n : ℕ) : Fin n → ℝ := fun i => if i.val = 0 then 1 else 0

def PositiveCompanion (h : ℕ → ℝ) (n : ℕ) : Prop :=
  ∃ a c : Fin n → ℝ, EntryNonneg (markovCompanion a) ∧ (∀ i, 0 ≤ c i) ∧
    Realizes h (markovCompanion a) (markovInput n) c

private theorem companion_advance {n : ℕ} (a : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    markovCompanion a ^ k *ᵥ markovInput n = Pi.single ⟨k, hk⟩ 1 := by
  induction k with
  | zero =>
    rw [pow_zero, one_mulVec]
    ext i
    simp [markovInput, Pi.single_apply, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih (by omega : k < n), mulVec_single_one]
    ext i
    have hnext : k + 1 ≠ n := by omega
    simp [markovCompanion, Matrix.col_apply, hnext, Pi.single_apply, Fin.ext_iff]

private theorem companion_final {n : ℕ} (a : Fin n → ℝ) (hn : 0 < n) :
    markovCompanion a ^ n *ᵥ markovInput n = a := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  rw [pow_succ', ← mulVec_mulVec, companion_advance a (by omega : k < k+1),
    mulVec_single_one]
  ext i
  simp [markovCompanion, Matrix.col_apply]

private theorem companion_moment_recurrence {n : ℕ} (a c : Fin n → ℝ) (hn : 0 < n) (j : ℕ) :
    moment (markovCompanion a) (markovInput n) c (j + n) =
      ∑ i, a i * moment (markovCompanion a) (markovInput n) c (j + i.val) := by
  unfold moment
  simp_rw [pow_add, ← mulVec_mulVec, companion_final a hn]
  conv_rhs =>
    enter [2, i]
    rw [companion_advance a i.isLt]
  simp_rw [dotProduct_mulVec, dotProduct_single_one]
  simp [dotProduct, mul_comm]

private theorem companion_initial {n : ℕ} (a c : Fin n → ℝ) (i : Fin n) :
    moment (markovCompanion a) (markovInput n) c i.val = c i := by
  rw [moment, companion_advance a i.isLt, dotProduct_single_one]

theorem positiveCompanion_iff_recurrence {h : ℕ → ℝ} {n : ℕ} :
    PositiveCompanion h n ↔ PositiveRecurrence h n := by
  cases n with
  | zero =>
    constructor
    · rintro ⟨a, c, _, _, hh⟩
      refine ⟨fun i => Fin.elim0 i, a, fun i => Fin.elim0 i, ?_⟩
      intro j
      simpa [moment, dotProduct] using (hh j).symm
    · rintro ⟨_, a, _, hh⟩
      refine ⟨a, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
      intro j
      simpa [moment, dotProduct] using (hh j).symm
  | succ k =>
    have hn : 0 < k+1 := by omega
    constructor
    · rintro ⟨a, c, hA, hc, hh⟩
      refine ⟨fun i => (hh i.val ▸ companion_initial a c i) ▸ hc i, a, ?_, ?_⟩
      · intro i
        simpa [markovCompanion] using hA i ⟨k, by omega⟩
      · intro j
        have hm : ∀ j, moment (markovCompanion a) (markovInput (k + 1)) c j = h j := hh
        simpa only [hm] using companion_moment_recurrence a c hn j
    · rintro ⟨hi, a, ha, hh⟩
      let c : Fin (k+1) → ℝ := fun i => h i.val
      refine ⟨a, c, ?_, hi, ?_⟩
      · intro i j
        unfold markovCompanion
        split
        · exact ha i
        · split <;> norm_num
      · intro j
        induction j using Nat.strong_induction_on with
        | h j IH =>
          by_cases hj : j < k+1
          · exact companion_initial a c ⟨j, hj⟩
          · let q := j - (k+1)
            have hq : q + (k+1) = j := by dsimp [q]; omega
            rw [← hq, companion_moment_recurrence a c hn, hh q]
            apply Finset.sum_congr rfl
            intro i _
            have hsmall : q + i.val < j := by have := i.isLt; omega
            rw [IH _ hsmall]

theorem positiveCompanion_minimal_iff {h : ℕ → ℝ} {n : ℕ} :
    (PositiveCompanion h n ∧ ∀ m < n, ¬ PositiveCompanion h m) ↔ MinimalMarkovOrder h n := by
  simp only [MinimalMarkovOrder, positiveCompanion_iff_recurrence]

theorem cosine_companion_order_four {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    PositiveCompanion (cosine r) 4 ∧ ∀ m < 4, ¬ PositiveCompanion (cosine r) m :=
  positiveCompanion_minimal_iff.mpr (cosine_markov_order_four hr hr₁)

theorem sine_companion_order_four {r a : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (ha : 0 < a) (ha₁ : a ≤ 1) :
    PositiveCompanion (sine r a) 4 ∧ ∀ m < 4, ¬ PositiveCompanion (sine r a) m :=
  positiveCompanion_minimal_iff.mpr (sine_markov_order_four hr hr₁ ha ha₁)

end PositiveRealizationOrder
