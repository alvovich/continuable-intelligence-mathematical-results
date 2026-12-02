import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open scoped BigOperators

namespace ThreePositionMemory

noncomputable section

abbrev Position := Fin 3
abbrev Channel := Position → ℝ

inductive Reading where
  | beacon (position : Position)
  | odometry (increment : Position)
  | erased (beaconMode : Bool)

structure ControllerStep where
  action : Bool → Reading → Position → ℝ
  action_nonneg : ∀ z y j, 0 ≤ action z y j
  action_sum : ∀ z y, ∑ j, action z y j = 1
  nextZero : Bool → Reading → Position → ℝ
  nextZero_mem : ∀ z y j, nextZero z y j ∈ Set.Icc (0 : ℝ) 1

def Valid (a : Channel) : Prop := ∀ j, a j ∈ Set.Icc (0 : ℝ) 1

def bitWeight (a : Channel) (z : Bool) (j : Position) : ℝ :=
  if z then 1 - a j else a j

theorem bitWeight_nonneg {a : Channel} (ha : Valid a) (z : Bool) (j : Position) :
    0 ≤ bitWeight a z j := by
  cases z
  · exact (ha j).1
  · exact sub_nonneg.mpr (ha j).2

@[simp] theorem sum_bitWeight (a : Channel) (j : Position) :
    ∑ z : Bool, bitWeight a z j = 1 := by
  simp [bitWeight]

def ControllerStep.writeZero (p : ControllerStep) (z : Bool) (y : Reading) : ℝ :=
  ∑ j, p.action z y j * p.nextZero z y j

theorem ControllerStep.writeZero_mem (p : ControllerStep) (z : Bool) (y : Reading) :
    p.writeZero z y ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun j _ => ?_, ?_⟩
  · exact mul_nonneg (p.action_nonneg z y j) (p.nextZero_mem z y j).1
  unfold writeZero
  calc
    _ ≤ ∑ j, p.action z y j := Finset.sum_le_sum fun j _ =>
      mul_le_of_le_one_right (p.action_nonneg z y j) (p.nextZero_mem z y j).2
    _ = 1 := p.action_sum z y

/-- Joint mass of previous position, bit, and a fresh independent increment. -/
def cleanMass (a : Channel) (i : Position) (z : Bool) (_d : Position) : ℝ :=
  bitWeight a z i / 9

/-- Exact expected success on a reliable odometry reading. -/
def cleanSuccess (p : ControllerStep) (a : Channel) : ℝ :=
  ∑ d, ∑ z : Bool, ∑ i, cleanMass a i z d * p.action z (.odometry d) (i + d)

/-- The next conditional bit law from the literal joint mass and the policy. -/
def cleanTransition (p : ControllerStep) (a : Channel) (j : Position) : ℝ :=
  3 * ∑ d, ∑ z : Bool, cleanMass a (j - d) z d * p.writeZero z (.odometry d)

theorem cleanTransition_eq (p : ControllerStep) (a : Channel) (j : Position) :
    cleanTransition p a j =
    (∑ d, (p.writeZero false (.odometry d) * a (j - d) +
      p.writeZero true (.odometry d) * (1 - a (j - d)))) / 3 := by
  unfold cleanTransition cleanMass
  simp only [Fintype.sum_bool, bitWeight, Bool.false_eq_true, ↓reduceIte]
  rw [Finset.mul_sum, Finset.sum_div]
  congr 1
  ext d
  ring

theorem cleanTransition_valid (p : ControllerStep) {a : Channel} (ha : Valid a) :
    Valid (cleanTransition p a) := by
  intro j
  rw [cleanTransition_eq]
  have term (d : Position) :
      p.writeZero false (.odometry d) * a (j-d) +
        p.writeZero true (.odometry d) * (1-a (j-d)) ∈ Set.Icc (0 : ℝ) 1 := by
    have h₀ := p.writeZero_mem false (.odometry d)
    have h₁ := p.writeZero_mem true (.odometry d)
    have h := ha (j-d)
    have hn : 0 ≤ 1-a (j-d) := sub_nonneg.mpr h.2
    refine ⟨add_nonneg (mul_nonneg h₀.1 h.1) (mul_nonneg h₁.1 hn), ?_⟩
    nlinarith [mul_le_of_le_one_left h.1 h₀.2, mul_le_of_le_one_left hn h₁.2]
  refine ⟨div_nonneg (Finset.sum_nonneg fun d _ => (term d).1) (by norm_num), ?_⟩
  have h := Finset.sum_le_sum (fun d (_ : d ∈ Finset.univ) => (term d).2)
  norm_num at h
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr (by linarith)

def upper (a : Channel) : ℝ := max (a 0) (max (a 1) (a 2))
def lower (a : Channel) : ℝ := min (a 0) (min (a 1) (a 2))
def oscillation (a : Channel) : ℝ := upper a - lower a

theorem le_upper (a : Channel) (i : Position) : a i ≤ upper a := by
  fin_cases i <;> simp [upper]

theorem lower_le (a : Channel) (i : Position) : lower a ≤ a i := by
  fin_cases i <;> simp [lower]

theorem upper_attained (a : Channel) : ∃ i, upper a = a i := by
  unfold upper
  rcases max_choice (a 0) (max (a 1) (a 2)) with h | h
  · exact ⟨0, h⟩
  · rcases max_choice (a 1) (a 2) with h' | h'
    · exact ⟨1, h.trans h'⟩
    · exact ⟨2, h.trans h'⟩

theorem lower_attained (a : Channel) : ∃ i, lower a = a i := by
  unfold lower
  rcases min_choice (a 0) (min (a 1) (a 2)) with h | h
  · exact ⟨0, h⟩
  · rcases min_choice (a 1) (a 2) with h' | h'
    · exact ⟨1, h.trans h'⟩
    · exact ⟨2, h.trans h'⟩

theorem oscillation_nonneg (a : Channel) : 0 ≤ oscillation a :=
  sub_nonneg.mpr ((lower_le a 0).trans (le_upper a 0))

theorem oscillation_le_one {a : Channel} (ha : Valid a) : oscillation a ≤ 1 := by
  obtain ⟨i, hi⟩ := upper_attained a
  obtain ⟨j, hj⟩ := lower_attained a
  unfold oscillation
  rw [hi, hj]
  linarith [(ha i).2, (ha j).1]

private theorem sum_three_abs (a b c : ℝ) :
    |a-b| + |b-c| + |c-a| = 2 * (max a (max b c) - min a (min b c)) := by
  simp only [max_def, min_def]
  repeat' split
  all_goals
    repeat' first | rw [abs_of_nonneg (by linarith)] | rw [abs_of_nonpos (by linarith)]
  all_goals linarith

theorem cyclic_difference (a : Channel) {j k : Position} (h : j ≠ k) :
    ∑ d : Position, |a (j - d) - a (k - d)| = 2 * oscillation a := by
  have h₁ := sum_three_abs (a 0) (a 1) (a 2)
  change _ = 2 * (max (a 0) (max (a 1) (a 2)) - min (a 0) (min (a 1) (a 2)))
  rw [← h₁, Fin.sum_univ_three]
  fin_cases j <;> fin_cases k <;> try exact (h rfl).elim
  · change |a 0 - a 1| + |a 2 - a 0| + |a 1 - a 2| = _
    simp only [abs_sub_comm, add_assoc, add_comm, add_left_comm]
  · change |a 0 - a 2| + |a 2 - a 1| + |a 1 - a 0| = _
    simp only [abs_sub_comm, add_comm, add_left_comm]
  · change |a 1 - a 0| + |a 0 - a 2| + |a 2 - a 1| = _
    simp only [abs_sub_comm, add_assoc, add_comm, add_left_comm]
  · change |a 1 - a 2| + |a 0 - a 1| + |a 2 - a 0| = _
    simp only [abs_sub_comm, add_comm, add_left_comm]
  · change |a 2 - a 0| + |a 1 - a 2| + |a 0 - a 1| = _
    simp only [abs_sub_comm, add_comm, add_left_comm]
  · change |a 2 - a 1| + |a 1 - a 0| + |a 0 - a 2| = _
    simp only [abs_sub_comm, add_comm, add_left_comm]

theorem clean_contraction (p : ControllerStep) (a : Channel) :
    oscillation (cleanTransition p a) ≤ (2 / 3) * oscillation a := by
  obtain ⟨j, hj⟩ := upper_attained (cleanTransition p a)
  obtain ⟨k, hk⟩ := lower_attained (cleanTransition p a)
  unfold oscillation
  rw [hj, hk]
  by_cases heq : j = k
  · rw [heq, sub_self]
    exact mul_nonneg (by norm_num) (oscillation_nonneg a)
  · have hsum := cyclic_difference a heq
    rw [cleanTransition_eq, cleanTransition_eq, ← sub_div, ← Finset.sum_sub_distrib]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
    change _ ≤ 2 / 3 * oscillation a * 3
    calc
      _ ≤ ∑ d : Position, |a (j-d) - a (k-d)| := by
        apply Finset.sum_le_sum
        intro d _
        have hα := p.writeZero_mem false (.odometry d)
        have hβ := p.writeZero_mem true (.odometry d)
        have hdiff : |p.writeZero false (.odometry d) - p.writeZero true (.odometry d)| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hα.1, hβ.2], by linarith [hα.2, hβ.1]⟩
        calc
          _ = (p.writeZero false (.odometry d) - p.writeZero true (.odometry d)) *
              (a (j-d) - a (k-d)) := by ring
          _ ≤ |_| := le_abs_self _
          _ = |p.writeZero false (.odometry d) - p.writeZero true (.odometry d)| *
              |a (j-d) - a (k-d)| := abs_mul _ _
          _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) hdiff
      _ = _ := by rw [hsum]; ring

end

end ThreePositionMemory
