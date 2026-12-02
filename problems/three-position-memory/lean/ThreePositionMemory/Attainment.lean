import ThreePositionMemory.Channel

open scoped BigOperators

namespace ThreePositionMemory

noncomputable section

theorem sum_shift (f : Position → ℝ) (d : Position) :
    (∑ i, f (i + d)) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight d) f

theorem cleanSuccess_le (p : ControllerStep) (a : Channel) :
    cleanSuccess p a ≤ (1 + oscillation a) / 3 := by
  have bound (z : Bool) (d : Position) (u : ℝ)
      (hu : ∀ i, bitWeight a z i ≤ u) :
      (∑ i, cleanMass a i z d * p.action z (.odometry d) (i + d)) ≤ u / 9 := by
    calc
      _ ≤ ∑ i, (u / 9) * p.action z (.odometry d) (i + d) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hu i) (by norm_num))
          (p.action_nonneg _ _ _)
      _ = _ := by
        rw [← Finset.mul_sum, sum_shift, p.action_sum, mul_one]
  have hterm (d : Position) :
      (∑ z : Bool, ∑ i, cleanMass a i z d * p.action z (.odometry d) (i+d)) ≤
      (1 + oscillation a) / 9 := by
    rw [Fintype.sum_bool]
    have h₀ := bound false d (upper a) (le_upper a)
    have h₁ := bound true d (1-lower a) fun i => by
      exact sub_le_sub_left (lower_le a i) 1
    unfold oscillation
    linarith
  unfold cleanSuccess
  calc
    _ ≤ ∑ _d : Position, (1 + oscillation a) / 9 :=
      Finset.sum_le_sum fun d _ => hterm d
    _ = _ := by simp; ring

/-- The decoder guesses one of two selected old positions, translated by the increment. -/
def extremaGuess (hi lo : Position) (z : Bool) : Reading → Position
  | .odometry d => (if z then lo else hi)+d
  | .beacon j => j
  | .erased _ => 0

def extremaDecoder (hi lo : Position) : ControllerStep where
  action z y j := if j = extremaGuess hi lo z y then 1 else 0
  action_nonneg := fun _ _ _ => by split <;> norm_num
  action_sum := fun _ _ => by simp
  nextZero := fun _ _ _ => 0
  nextZero_mem := fun _ _ _ => by norm_num

theorem cleanSuccess_attained (a : Channel) :
    ∃ p : ControllerStep, cleanSuccess p a = (1 + oscillation a)/3 := by
  obtain ⟨hi,hhi⟩ := upper_attained a
  obtain ⟨lo,hlo⟩ := lower_attained a
  refine ⟨extremaDecoder hi lo, ?_⟩
  unfold cleanSuccess
  have h (z : Bool) (d : Position) :
      (∑ i, cleanMass a i z d * (extremaDecoder hi lo).action z (.odometry d) (i+d)) =
        bitWeight a z (if z then lo else hi)/9 := by
    simp [extremaDecoder, extremaGuess, cleanMass, mul_ite]
  simp_rw [h]
  simp only [Fintype.sum_bool, bitWeight, Bool.false_eq_true, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    oscillation, hhi, hlo]
  ring

def guess (z : Bool) : Reading → Position
  | .beacon j => j
  | .odometry d => (if z then 1 else 0) + d
  | .erased _ => 0

def write (z : Bool) : Reading → Bool
  | .beacon j => j != 0
  | .odometry d => if d = 0 then z else !z
  | .erased _ => false

def optimalStep : ControllerStep where
  action z y j := if j = guess z y then 1 else 0
  action_nonneg z y j := by split <;> norm_num
  action_sum z y := by simp
  nextZero z y _ := if write z y then 0 else 1
  nextZero_mem z y _ := by split <;> norm_num

@[simp] theorem optimalStep_writeZero (z : Bool) (y : Reading) :
    optimalStep.writeZero z y = if write z y then 0 else 1 := by
  unfold ControllerStep.writeZero
  change (∑ j, (if j = guess z y then (1 : ℝ) else 0) *
    (if write z y then 0 else 1)) = _
  simp

def symmetric (u v : ℝ) : Channel := fun i => if i = 0 then u else v

theorem symmetric_valid {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : Valid (symmetric u v) := by
  intro i
  unfold symmetric
  split <;> assumption

theorem oscillation_symmetric {u v : ℝ} (h : v ≤ u) :
    oscillation (symmetric u v) = u - v := by
  have h₂ : (2 : Position) ≠ 0 := by decide
  simp [oscillation, upper, lower, symmetric, h₂, max_eq_left h, min_eq_right h]

theorem optimal_transition (u v : ℝ) :
    cleanTransition optimalStep (symmetric u v) =
      symmetric ((u + 2 - 2*v) / 3) ((2-u) / 3) := by
  funext j
  rw [cleanTransition_eq, Fin.sum_univ_three]
  fin_cases j
  · change ((optimalStep.writeZero false (.odometry 0) * symmetric u v 0 +
      optimalStep.writeZero true (.odometry 0) * (1-symmetric u v 0)) +
      (optimalStep.writeZero false (.odometry 1) * symmetric u v 2 +
      optimalStep.writeZero true (.odometry 1) * (1-symmetric u v 2)) +
      (optimalStep.writeZero false (.odometry 2) * symmetric u v 1 +
      optimalStep.writeZero true (.odometry 2) * (1-symmetric u v 1))) / 3 = _
    norm_num [write, symmetric, show (2 : Position) ≠ 0 by decide]; ring
  · change ((optimalStep.writeZero false (.odometry 0) * symmetric u v 1 +
      optimalStep.writeZero true (.odometry 0) * (1-symmetric u v 1)) +
      (optimalStep.writeZero false (.odometry 1) * symmetric u v 0 +
      optimalStep.writeZero true (.odometry 1) * (1-symmetric u v 0)) +
      (optimalStep.writeZero false (.odometry 2) * symmetric u v 2 +
      optimalStep.writeZero true (.odometry 2) * (1-symmetric u v 2))) / 3 = _
    norm_num [write, symmetric, show (2 : Position) ≠ 0 by decide]; ring
  · change ((optimalStep.writeZero false (.odometry 0) * symmetric u v 2 +
      optimalStep.writeZero true (.odometry 0) * (1-symmetric u v 2)) +
      (optimalStep.writeZero false (.odometry 1) * symmetric u v 1 +
      optimalStep.writeZero true (.odometry 1) * (1-symmetric u v 1)) +
      (optimalStep.writeZero false (.odometry 2) * symmetric u v 0 +
      optimalStep.writeZero true (.odometry 2) * (1-symmetric u v 0))) / 3 = _
    norm_num [write, symmetric, show (2 : Position) ≠ 0 by decide]; ring

theorem optimal_success (u v : ℝ) :
    cleanSuccess optimalStep (symmetric u v) = (1 + u-v)/3 := by
  unfold cleanSuccess
  have h (d : Position) (z : Bool) :
      (∑ i, cleanMass (symmetric u v) i z d *
        optimalStep.action z (.odometry d) (i+d)) =
        cleanMass (symmetric u v) (if z then 1 else 0) z d := by
    have hd (i : Position) :
        (i + d = (if z then 1 else 0) + d) ↔ i = (if z then 1 else 0) :=
      add_left_inj _
    simp [optimalStep, guess, hd]
  simp_rw [h]
  norm_num [Fintype.sum_bool, cleanMass, bitWeight, symmetric]; ring

/-- An arbitrary time-indexed sequence of policy steps after a reliable beacon. -/
def runChannel (steps : ℕ → ControllerStep) (a : Channel) : ℕ → Channel :=
  Nat.rec a (fun n previous => cleanTransition (steps n) previous)

theorem runChannel_valid (steps : ℕ → ControllerStep) {a : Channel} (ha : Valid a) (n : ℕ) :
    Valid (runChannel steps a n) := by
  induction n with
  | zero => exact ha
  | succ n ih => exact cleanTransition_valid _ ih

theorem runChannel_contraction (steps : ℕ → ControllerStep) {a : Channel} (ha : Valid a)
    (n : ℕ) : oscillation (runChannel steps a n) ≤ (2/3 : ℝ)^n := by
  induction n with
  | zero => simpa [runChannel] using oscillation_le_one ha
  | succ n ih =>
    rw [runChannel, pow_succ']
    exact (clean_contraction _ _).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem run_success_le (steps : ℕ → ControllerStep) {a : Channel} (ha : Valid a) (n : ℕ) :
    cleanSuccess (steps n) (runChannel steps a n) ≤ (1 + (2/3 : ℝ)^n)/3 := by
  exact (cleanSuccess_le _ _).trans
    (by gcongr; exact runChannel_contraction steps ha n)

theorem optimal_runChannel (n : ℕ) :
    ∃ u v : ℝ, v ≤ u ∧ u-v = (2/3 : ℝ)^n ∧
      runChannel (fun _ => optimalStep) (symmetric 1 0) n = symmetric u v := by
  induction n with
  | zero => exact ⟨1, 0, by norm_num, by norm_num, rfl⟩
  | succ n ih =>
    obtain ⟨u,v,hvu,hd,hr⟩ := ih
    refine ⟨(u+2-2*v)/3,(2-u)/3,by linarith,?_,?_⟩
    · rw [pow_succ', ← hd]
      ring
    · change cleanTransition optimalStep (runChannel (fun _ => optimalStep)
        (symmetric 1 0) n) = _
      rw [hr, optimal_transition]

theorem optimal_run_success (n : ℕ) :
    cleanSuccess optimalStep (runChannel (fun _ => optimalStep) (symmetric 1 0) n) =
      (1 + (2/3 : ℝ)^n)/3 := by
  obtain ⟨u,v,_,hd,hr⟩ := optimal_runChannel n
  rw [hr, optimal_success]
  linarith

end

end ThreePositionMemory
