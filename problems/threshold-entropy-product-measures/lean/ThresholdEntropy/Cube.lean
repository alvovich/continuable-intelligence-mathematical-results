import ThresholdEntropy.Statement

/-!
# Expectations on the cube
-/

set_option autoImplicit false

namespace ThresholdEntropy

open Finset

variable {n : ℕ} {q : Fin n → ℝ}

theorem bitProb_pos (hq : ∀ i, 0 < q i ∧ q i < 1) (i : Fin n) (b : Bool) : 0 < bitProb q i b := by
  rcases b with _ | _
  · simp [bitProb, (hq i).2]
  · simp [bitProb, (hq i).1]

theorem mu_pos (hq : ∀ i, 0 < q i ∧ q i < 1) (y : Cube n) : 0 < mu q y :=
  prod_pos fun i _ => bitProb_pos hq i (y i)

/-- Sums of products over the cube. -/
theorem sum_prod_cube (h : Fin n → Bool → ℝ) :
    ∑ y : Cube n, ∏ i, h i (y i) = ∏ i, (h i true + h i false) := by
  have e := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool)) h
  rw [Fintype.piFinset_univ] at e
  rw [← e]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]

/-- Independence. -/
theorem expect_prod (B : Finset (Fin n)) (u : Fin n → Bool → ℝ) :
    expect q (fun y => ∏ i ∈ B, u i (y i)) =
      ∏ i ∈ B, (q i * u i true + (1 - q i) * u i false) := by
  have h1 : ∀ y : Cube n, mu q y * ∏ i ∈ B, u i (y i) =
      ∏ i, (bitProb q i (y i) * if i ∈ B then u i (y i) else 1) := by
    intro y
    rw [prod_mul_distrib, mu, prod_ite_mem, univ_inter]
  rw [expect]
  simp only [h1]
  rw [sum_prod_cube fun i b => bitProb q i b * if i ∈ B then u i b else 1]
  rw [← univ_inter B, ← prod_ite_mem]
  refine prod_congr rfl fun i _ => ?_
  simp only [univ_inter]
  split_ifs
  · simp [bitProb]
  · simp [bitProb]

theorem sum_mu : ∑ y, mu q y = 1 := by
  have h := expect_prod (q := q) ∅ fun _ _ => 1
  simpa [expect] using h

theorem expect_const (c : ℝ) : expect q (fun _ => c) = c := by
  rw [expect, ← sum_mul, sum_mu, one_mul]

theorem expect_mono (hq : ∀ i, 0 < q i ∧ q i < 1) {f g : Cube n → ℝ} (h : ∀ y, f y ≤ g y) :
    expect q f ≤ expect q g :=
  sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (mu_pos hq y).le

theorem expect_nonneg (hq : ∀ i, 0 < q i ∧ q i < 1) {f : Cube n → ℝ} (h : ∀ y, 0 ≤ f y) :
    0 ≤ expect q f :=
  sum_nonneg fun y _ => mul_nonneg (mu_pos hq y).le (h y)

theorem expect_add (f g : Cube n → ℝ) :
    expect q (fun y => f y + g y) = expect q f + expect q g := by
  simp only [expect, mul_add, sum_add_distrib]

theorem expect_sub (f g : Cube n → ℝ) :
    expect q (fun y => f y - g y) = expect q f - expect q g := by
  simp only [expect, mul_sub, sum_sub_distrib]

theorem expect_smul (c : ℝ) (f : Cube n → ℝ) :
    expect q (fun y => c * f y) = c * expect q f := by
  simp only [expect, mul_sum]
  exact sum_congr rfl fun y _ => by ring

theorem expect_sum {ι : Type*} (s : Finset ι) (f : ι → Cube n → ℝ) :
    expect q (fun y => ∑ j ∈ s, f j y) = ∑ j ∈ s, expect q (f j) := by
  simp only [expect, mul_sum]
  exact sum_comm

theorem abs_expect_le (hq : ∀ i, 0 < q i ∧ q i < 1) (f : Cube n → ℝ) :
    |expect q f| ≤ expect q fun y => |f y| := by
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine sum_congr rfl fun y _ => ?_
  rw [abs_mul, abs_of_pos (mu_pos hq y)]

/-! ### Resampling a set of coordinates -/

/-- Exchange of the coordinates in `B` between two points. -/
theorem sum_exchange (B : Finset (Fin n)) (F : Cube n → Cube n → ℝ) :
    ∑ z, ∑ x, F z x = ∑ z, ∑ x, F (B.piecewise x z) (B.piecewise z x) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  have hinv : Function.Involutive fun p : Cube n × Cube n =>
      (B.piecewise p.2 p.1, B.piecewise p.1 p.2) := by
    rintro ⟨z, x⟩
    ext i
    · by_cases h : i ∈ B <;> simp [h]
    · by_cases h : i ∈ B <;> simp [h]
  exact (Equiv.sum_comp hinv.toPerm fun p : Cube n × Cube n => F p.1 p.2).symm

theorem mu_exchange (B : Finset (Fin n)) (z x : Cube n) :
    mu q (B.piecewise x z) * mu q (B.piecewise z x) = mu q z * mu q x := by
  rw [mu, mu, mu, mu, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ B
  · simp [h, mul_comm]
  · simp [h]

/-- Resampling the coordinates in `B`. -/
theorem expect_resample (B : Finset (Fin n)) (h : Cube n → ℝ) :
    expect q h = expect q fun z => expect q fun x => h (B.piecewise x z) := by
  have e1 : expect q h = ∑ z, ∑ x, mu q z * mu q x * h z := by
    rw [expect]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_mul, ← mul_sum, sum_mu, mul_one]
  rw [e1, sum_exchange B]
  rw [expect]
  refine sum_congr rfl fun z _ => ?_
  rw [expect, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mu_exchange]
  ring

/-- One term of the resampling. -/
theorem resample_ge (hq : ∀ i, 0 < q i ∧ q i < 1) (B : Finset (Fin n)) (h : Cube n → ℝ)
    (h0 : ∀ y, 0 ≤ h y) (z x₀ : Cube n) :
    (∏ i ∈ B, bitProb q i (x₀ i)) * h (B.piecewise x₀ z) ≤
      expect q fun x => h (B.piecewise x z) := by
  have e1 : ∏ i ∈ B, bitProb q i (x₀ i) =
      expect q fun x => ∏ i ∈ B, if x i = x₀ i then (1 : ℝ) else 0 := by
    rw [expect_prod B fun i b => if b = x₀ i then (1 : ℝ) else 0]
    refine prod_congr rfl fun i _ => ?_
    rcases hb : x₀ i with _ | _ <;> simp [bitProb]
  rw [e1, mul_comm, ← expect_smul]
  refine expect_mono hq fun x => ?_
  by_cases hx : ∀ i ∈ B, x i = x₀ i
  · have e2 : B.piecewise x z = B.piecewise x₀ z := by
      ext i
      by_cases hi : i ∈ B
      · simp [hi, hx i hi]
      · simp [hi]
    rw [e2, prod_congr rfl fun i hi => if_pos (hx i hi), prod_const_one, mul_one]
  · push Not at hx
    obtain ⟨i, hi, hne⟩ := hx
    rw [prod_eq_zero hi (if_neg hne), mul_zero]
    exact h0 _

end ThresholdEntropy
