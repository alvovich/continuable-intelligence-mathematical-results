import ThresholdEntropy.Fourier

/-!
# The reference weights

For a set `B` of coordinates and a point `y` the weight `refWeight` is proportional to
`∏_{i ∈ B} θ_i W_i(y_i)`, `W_i(b) = 4 (1 - P(y_i = b))`; note `P(y_i = b) W_i(b) = σ_i²`.
-/

set_option autoImplicit false

namespace ThresholdEntropy

open Finset

variable {n : ℕ} {q : Fin n → ℝ}

/-- The weight of a bit. -/
def bitWeight (q : Fin n → ℝ) (i : Fin n) (b : Bool) : ℝ := 4 * (1 - bitProb q i b)

theorem bitWeight_nonneg (hq : ∀ i, 0 < q i ∧ q i < 1) (i : Fin n) (b : Bool) :
    0 ≤ bitWeight q i b := by
  have h := hq i
  rcases b with _ | _
  · simp only [bitWeight, bitProb, Bool.false_eq_true, if_false]; linarith
  · simp only [bitWeight, bitProb, if_true]; linarith

theorem bitWeight_le (hq : ∀ i, 0 < q i ∧ q i < 1) (i : Fin n) (b : Bool) :
    bitWeight q i b ≤ 4 := by
  have h := bitProb_pos hq i b
  rw [bitWeight]
  linarith

theorem bitProb_mul_bitWeight (hq : ∀ i, 0 < q i ∧ q i < 1) (i : Fin n) (b : Bool) :
    bitProb q i b * bitWeight q i b = sigma q i ^ 2 := by
  rw [sigma_sq hq]
  rcases b with _ | _
  · simp only [bitWeight, bitProb, Bool.false_eq_true, if_false]; ring
  · simp only [bitWeight, bitProb, if_true]; ring

/-- The sum `X = ∑ θ_i W_i(y_i)`. -/
def total (q θ : Fin n → ℝ) (y : Cube n) : ℝ := ∑ i, θ i * bitWeight q i (y i)

/-- The unnormalized weight of `B`. -/
noncomputable def rawWeight (q θ : Fin n → ℝ) (B : Finset (Fin n)) (y : Cube n) : ℝ :=
  (∏ i ∈ B, θ i * bitWeight q i (y i) / 2) * Real.exp (-(total q θ y) / 2)

theorem rawWeight_nonneg (hq : ∀ i, 0 < q i ∧ q i < 1) {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    (B : Finset (Fin n)) (y : Cube n) : 0 ≤ rawWeight q θ B y := by
  rw [rawWeight]
  refine mul_nonneg (prod_nonneg fun i _ => ?_) (Real.exp_pos _).le
  have := mul_nonneg (hθ i) (bitWeight_nonneg hq i (y i))
  linarith

theorem sum_rawWeight_le (hq : ∀ i, 0 < q i ∧ q i < 1) {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    (y : Cube n) : ∑ B : Finset (Fin n), rawWeight q θ B y ≤ 1 := by
  simp only [rawWeight]
  rw [← sum_mul]
  have h1 : ∑ B : Finset (Fin n), ∏ i ∈ B, θ i * bitWeight q i (y i) / 2 =
      ∏ i, (1 + θ i * bitWeight q i (y i) / 2) := by
    rw [prod_one_add, powerset_univ]
  have h2 : ∏ i, (1 + θ i * bitWeight q i (y i) / 2) ≤
      ∏ i, Real.exp (θ i * bitWeight q i (y i) / 2) := by
    refine prod_le_prod (fun i _ => ?_) fun i _ => ?_
    · have := mul_nonneg (hθ i) (bitWeight_nonneg hq i (y i))
      linarith
    · have := Real.add_one_le_exp (θ i * bitWeight q i (y i) / 2)
      linarith
  have h3 : ∏ i, Real.exp (θ i * bitWeight q i (y i) / 2) = Real.exp (total q θ y / 2) := by
    rw [← Real.exp_sum, total, sum_div]
  rw [h1]
  calc (∏ i, (1 + θ i * bitWeight q i (y i) / 2)) * Real.exp (-(total q θ y) / 2)
      ≤ Real.exp (total q θ y / 2) * Real.exp (-(total q θ y) / 2) := by
        rw [← h3]
        gcongr
    _ = 1 := by rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]

/-- The weight of `B`, with parameters that depend on the size of `B`. -/
noncomputable def refWeight (q : Fin n → ℝ) (θ : ℕ → Fin n → ℝ) (B : Finset (Fin n)) (y : Cube n) :
    ℝ := (1 / 2) ^ #B * rawWeight q (θ #B) B y

theorem refWeight_nonneg (hq : ∀ i, 0 < q i ∧ q i < 1) {θ : ℕ → Fin n → ℝ} (hθ : ∀ m i, 0 ≤ θ m i)
    (B : Finset (Fin n)) (y : Cube n) : 0 ≤ refWeight q θ B y :=
  mul_nonneg (by positivity) (rawWeight_nonneg hq (hθ _) B y)

theorem sum_half_pow (N : ℕ) : ∑ m ∈ range N, (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := by
  have h : ∑ m ∈ range N, (1 / 2 : ℝ) ^ (m + 1) = 1 - (1 / 2) ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have : (0 : ℝ) < (1 / 2) ^ N := by positivity
  linarith

/-- The total weight of the nonempty sets is at most one. -/
theorem sum_refWeight_le (hq : ∀ i, 0 < q i ∧ q i < 1) {θ : ℕ → Fin n → ℝ} (hθ : ∀ m i, 0 ≤ θ m i)
    (y : Cube n) : ∑ B : Finset (Fin n) with B.Nonempty, refWeight q θ B y ≤ 1 := by
  have h1 : ∀ B : Finset (Fin n), B.Nonempty → refWeight q θ B y ≤
      ∑ m ∈ range n, (1 / 2 : ℝ) ^ (m + 1) * rawWeight q (θ (m + 1)) B y := by
    intro B hB
    have hpos : 0 < #B := card_pos.2 hB
    have hle : #B ≤ n := by simpa using card_le_univ B
    have e : #B - 1 + 1 = #B := by omega
    have h2 := single_le_sum (f := fun m => (1 / 2 : ℝ) ^ (m + 1) * rawWeight q (θ (m + 1)) B y)
      (fun m _ => mul_nonneg (by positivity) (rawWeight_nonneg hq (hθ _) B y))
      (mem_range.2 (by omega : #B - 1 < n))
    simp only [e] at h2
    exact h2
  calc ∑ B : Finset (Fin n) with B.Nonempty, refWeight q θ B y
      ≤ ∑ B : Finset (Fin n) with B.Nonempty,
          ∑ m ∈ range n, (1 / 2 : ℝ) ^ (m + 1) * rawWeight q (θ (m + 1)) B y :=
        sum_le_sum fun B hB => h1 B (mem_filter.1 hB).2
    _ ≤ ∑ B : Finset (Fin n),
          ∑ m ∈ range n, (1 / 2 : ℝ) ^ (m + 1) * rawWeight q (θ (m + 1)) B y :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun B _ _ => sum_nonneg fun m _ =>
          mul_nonneg (by positivity) (rawWeight_nonneg hq (hθ _) B y)
    _ = ∑ m ∈ range n, (1 / 2 : ℝ) ^ (m + 1) *
          ∑ B : Finset (Fin n), rawWeight q (θ (m + 1)) B y := by
        rw [sum_comm]
        exact sum_congr rfl fun m _ => (mul_sum _ _ _).symm
    _ ≤ ∑ m ∈ range n, (1 / 2 : ℝ) ^ (m + 1) * 1 := by
        refine sum_le_sum fun m _ => ?_
        exact mul_le_mul_of_nonneg_left (sum_rawWeight_le hq (hθ _) y) (by positivity)
    _ ≤ 1 := by
        simp only [mul_one]
        exact sum_half_pow n

/-- The lower bound for the expected weight on an event that is hit from a set `N`. -/
theorem expect_rawWeight_ge (hq : ∀ i, 0 < q i ∧ q i < 1) {θ : Fin n → ℝ} (hθ0 : ∀ i, 0 ≤ θ i)
    (hθ1 : ∀ i, θ i ≤ 1) (B : Finset (Fin n)) (a N : Cube n → ℝ) (ha : ∀ y, 0 ≤ a y)
    (hN : ∀ z, N z = 0 ∨ N z = 1 ∧ ∃ x₀, a (B.piecewise x₀ z) = 1) :
    (∏ i ∈ B, sigma q i ^ 2 * θ i / 2) * Real.exp (-(2 * #B)) *
      expect q (fun z => N z * Real.exp (-(total q θ z) / 2)) ≤
      expect q fun y => a y * rawWeight q θ B y := by
  rw [expect_resample B (fun y => a y * rawWeight q θ B y), ← expect_smul]
  refine expect_mono hq fun z => ?_
  have hpos : ∀ y, 0 ≤ a y * rawWeight q θ B y := fun y =>
    mul_nonneg (ha y) (rawWeight_nonneg hq hθ0 B y)
  rcases hN z with h | ⟨h, x₀, hx₀⟩
  · rw [h, zero_mul, mul_zero]
    exact expect_nonneg hq fun x => hpos _
  · refine le_trans ?_ (resample_ge hq B _ hpos z x₀)
    rw [h, one_mul, hx₀, one_mul, rawWeight]
    have h1 : ∏ i ∈ B, θ i * bitWeight q i (B.piecewise x₀ z i) / 2 =
        ∏ i ∈ B, θ i * bitWeight q i (x₀ i) / 2 :=
      prod_congr rfl fun i hi => by rw [piecewise_eq_of_mem _ _ _ hi]
    have h2 : (∏ i ∈ B, bitProb q i (x₀ i)) * ∏ i ∈ B, θ i * bitWeight q i (x₀ i) / 2 =
        ∏ i ∈ B, sigma q i ^ 2 * θ i / 2 := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [← bitProb_mul_bitWeight hq i (x₀ i)]
      ring
    have h3 : total q θ (B.piecewise x₀ z) ≤ total q θ z + 4 * #B := by
      have h4 : ∀ i ∈ (univ : Finset (Fin n)), θ i * bitWeight q i (B.piecewise x₀ z i) ≤
          θ i * bitWeight q i (z i) + if i ∈ B then 4 else 0 := by
        intro i _
        have hw := bitWeight_nonneg hq i (z i)
        by_cases hi : i ∈ B
        · rw [piecewise_eq_of_mem _ _ _ hi, if_pos hi]
          have h5 := bitWeight_le hq i (x₀ i)
          have h6 := bitWeight_nonneg hq i (x₀ i)
          nlinarith [hθ0 i, hθ1 i, mul_nonneg (hθ0 i) hw]
        · rw [piecewise_eq_of_notMem _ _ _ hi, if_neg hi, add_zero]
      have h5 := sum_le_sum h4
      rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul] at h5
      rw [total, total]
      linarith
    have h4 : Real.exp (-(2 * #B)) * Real.exp (-(total q θ z) / 2) ≤
        Real.exp (-(total q θ (B.piecewise x₀ z)) / 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith
    have hprod : 0 ≤ ∏ i ∈ B, sigma q i ^ 2 * θ i / 2 := prod_nonneg fun i _ => by
      have := hθ0 i
      positivity
    rw [h1, ← mul_assoc, h2, mul_assoc]
    gcongr

/-- A form of Markov's inequality. -/
theorem expect_exp_ge (hq : ∀ i, 0 < q i ∧ q i < 1) (N X : Cube n → ℝ)
    (hN : ∀ z, N z = 0 ∨ N z = 1) {M r : ℝ} (hr : 0 < r)
    (hM : expect q (fun z => Real.exp (X z)) ≤ M) (hrM : r ^ 2 * M ≤ expect q N / 2) :
    r * (expect q N / 2) ≤ expect q fun z => N z * Real.exp (-(X z) / 2) := by
  have key : ∀ z, r * (N z - r ^ 2 * Real.exp (X z)) ≤ N z * Real.exp (-(X z) / 2) := by
    intro z
    set v := Real.exp (-(X z) / 2) with hv
    have hv0 : 0 < v := Real.exp_pos _
    have hX : Real.exp (X z) * v ^ 2 = 1 := by
      rw [hv, ← Real.exp_nat_mul, ← Real.exp_add]
      have e : X z + ((2 : ℕ) : ℝ) * (-X z / 2) = 0 := by push_cast; ring
      rw [e, Real.exp_zero]
    have hE : 0 < Real.exp (X z) := Real.exp_pos _
    rcases hN z with h | h
    · rw [h]
      have : 0 < r * (r ^ 2 * Real.exp (X z)) := by positivity
      linarith
    · rw [h, one_mul]
      rcases le_total r v with hrv | hrv
      · have : 0 < r * (r ^ 2 * Real.exp (X z)) := by positivity
        linarith
      · have h1 : 1 ≤ r ^ 2 * Real.exp (X z) := by
          rw [← hX]
          have : v ^ 2 ≤ r ^ 2 := by gcongr
          nlinarith
        have : r * (1 - r ^ 2 * Real.exp (X z)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith)
        linarith
  have h1 := expect_mono hq key
  rw [expect_smul, expect_sub, expect_smul] at h1
  have h2 : r ^ 2 * expect q (fun z => Real.exp (X z)) ≤ r ^ 2 * M := by gcongr
  have h3 : r * (expect q N / 2) ≤
      r * (expect q N - r ^ 2 * expect q fun z => Real.exp (X z)) := by
    gcongr
    linarith
  exact h3.trans h1

/-- The constant `(e ^ 4 - 1) / 2`. -/
noncomputable def c₀ : ℝ := (Real.exp 4 - 1) / 2

theorem c₀_nonneg : 0 ≤ c₀ := by
  have := Real.add_one_le_exp (4 : ℝ)
  rw [c₀]
  linarith

theorem exp_le_chord {x : ℝ} (h0 : 0 ≤ x) (h4 : x ≤ 4) :
    Real.exp x ≤ 1 + x / 4 * (Real.exp 4 - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 4) (by linarith : 0 ≤ 1 - x / 4)
    (by linarith : 0 ≤ x / 4) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  have e : x / 4 * 4 = x := by ring
  rw [e] at h
  linarith

/-- The exponential moment of the total. -/
theorem expect_exp_total_le (hq : ∀ i, 0 < q i ∧ q i < 1) {θ : Fin n → ℝ} (hθ0 : ∀ i, 0 ≤ θ i)
    (hθ1 : ∀ i, θ i ≤ 1) :
    expect q (fun z => Real.exp (total q θ z)) ≤ Real.exp (c₀ * ∑ i, sigma q i ^ 2 * θ i) := by
  have h1 : ∀ z : Cube n, Real.exp (total q θ z) =
      ∏ i, Real.exp (θ i * bitWeight q i (z i)) := fun z => by rw [total, Real.exp_sum]
  simp only [h1]
  rw [expect_prod univ fun i b => Real.exp (θ i * bitWeight q i b), mul_sum, Real.exp_sum]
  refine prod_le_prod (fun i _ => ?_) fun i _ => ?_
  · have := hq i
    have h2 := Real.exp_pos (θ i * bitWeight q i true)
    have h3 := Real.exp_pos (θ i * bitWeight q i false)
    have h4 : 0 ≤ 1 - q i := by linarith
    have h5 : 0 ≤ q i := this.1.le
    positivity
  · have hb : ∀ b, Real.exp (θ i * bitWeight q i b) ≤
        1 + θ i * bitWeight q i b / 4 * (Real.exp 4 - 1) := fun b =>
      exp_le_chord (mul_nonneg (hθ0 i) (bitWeight_nonneg hq i b))
        (by nlinarith [hθ0 i, hθ1 i, bitWeight_nonneg hq i b, bitWeight_le hq i b])
    have hqi := hq i
    have ht := mul_le_mul_of_nonneg_left (hb true) hqi.1.le
    have hf := mul_le_mul_of_nonneg_left (hb false) (by linarith : 0 ≤ 1 - q i)
    have e1 : q i * bitWeight q i true = sigma q i ^ 2 := by
      have := bitProb_mul_bitWeight hq i true
      simpa [bitProb] using this
    have e2 : (1 - q i) * bitWeight q i false = sigma q i ^ 2 := by
      have := bitProb_mul_bitWeight hq i false
      simpa [bitProb] using this
    have e3 : q i * (1 + θ i * bitWeight q i true / 4 * (Real.exp 4 - 1)) +
        (1 - q i) * (1 + θ i * bitWeight q i false / 4 * (Real.exp 4 - 1)) =
        1 + c₀ * (sigma q i ^ 2 * θ i) := by
      rw [c₀]
      linear_combination (θ i / 4 * (Real.exp 4 - 1)) * e1 + (θ i / 4 * (Real.exp 4 - 1)) * e2
    have h4 := Real.add_one_le_exp (c₀ * (sigma q i ^ 2 * θ i))
    linarith

/-- The set of points at which `g` is not constant on the `B`-cube, as an indicator. -/
noncomputable def nonconst (g : Cube n → ℝ) (B : Finset (Fin n)) (z : Cube n) : ℝ :=
  open Classical in if ∃ x, g (B.piecewise x z) ≠ g z then 1 else 0

theorem nonconst_eq (g : Cube n → ℝ) (B : Finset (Fin n)) (z : Cube n) :
    nonconst g B z = 0 ∨ nonconst g B z = 1 := by
  rw [nonconst]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A coefficient of `g` is at most the probability of this set times `σ_B`. -/
theorem abs_fourier_le (hq : ∀ i, 0 < q i ∧ q i < 1) (g : Cube n → ℝ) (hg : ∀ y, |g y| ≤ 1)
    {B : Finset (Fin n)} (hB : B.Nonempty) :
    |fourier q g B| ≤ (∏ i ∈ B, sigma q i) * expect q (nonconst g B) := by
  rw [fourier, expect_resample B]
  refine (abs_expect_le hq _).trans ?_
  rw [← expect_smul]
  refine expect_mono hq fun z => ?_
  have h1 : ∀ x : Cube n, ∏ i ∈ B, phi q i (B.piecewise x z i) = ∏ i ∈ B, phi q i (x i) := fun x =>
    prod_congr rfl fun i hi => by rw [piecewise_eq_of_mem _ _ _ hi]
  simp only [h1]
  by_cases h : ∃ x, g (B.piecewise x z) ≠ g z
  · rw [nonconst, if_pos h, mul_one]
    refine (abs_expect_le hq _).trans ?_
    have h2 : ∏ i ∈ B, sigma q i = expect q fun x => ∏ i ∈ B, |phi q i (x i)| := by
      rw [expect_prod B fun i b => |phi q i b|]
      exact prod_congr rfl fun i _ => (phi_abs_mean hq i).symm
    rw [h2]
    refine expect_mono hq fun x => ?_
    rw [abs_mul, abs_prod]
    exact mul_le_of_le_one_left (prod_nonneg fun i _ => abs_nonneg _) (hg _)
  · rw [nonconst, if_neg h, mul_zero]
    push Not at h
    simp only [h]
    rw [expect_smul, expect_prod B fun i b => phi q i b]
    obtain ⟨i, hi⟩ := hB
    rw [prod_eq_zero hi (phi_mean i), mul_zero, abs_zero]

end ThresholdEntropy
