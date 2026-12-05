import ThresholdEntropy.Cube

/-!
# Fourier coefficients

The kernel identity `∑_S f̂(S)² ∏_{i ∈ S} τ_i = ∑_{y, y'} μ(y) K_τ(y, y') f(y) f(y')`, Parseval, and
the coefficients of derivatives.
-/

set_option autoImplicit false

namespace ThresholdEntropy

open Finset

variable {n : ℕ} {q : Fin n → ℝ}

theorem sigma_pos (hq : ∀ i, 0 < q i ∧ q i < 1) (i : Fin n) : 0 < sigma q i := by
  have h := hq i
  have : 0 < q i * (1 - q i) := mul_pos h.1 (by linarith)
  rw [sigma]
  positivity

theorem sigma_sq (hq : ∀ i, 0 < q i ∧ q i < 1) (i : Fin n) :
    sigma q i ^ 2 = 4 * q i * (1 - q i) := by
  have h := hq i
  have : 0 < q i * (1 - q i) := mul_pos h.1 (by linarith)
  rw [sigma, mul_pow, Real.sq_sqrt this.le]
  ring

theorem sigma_sq_le_one (hq : ∀ i, 0 < q i ∧ q i < 1) (i : Fin n) : sigma q i ^ 2 ≤ 1 := by
  rw [sigma_sq hq]
  nlinarith [sq_nonneg (2 * q i - 1)]

theorem phi_true (i : Fin n) : phi q i true = 2 * (1 - q i) / sigma q i := by
  simp only [phi, sgn, if_true]
  congr 1
  ring

theorem phi_false (i : Fin n) : phi q i false = -(2 * q i) / sigma q i := by
  simp only [phi, sgn, Bool.false_eq_true, if_false]
  congr 1
  ring

/-- The mean of `φ_i` is zero. -/
theorem phi_mean (i : Fin n) : q i * phi q i true + (1 - q i) * phi q i false = 0 := by
  rw [phi_true, phi_false]
  ring

/-- The mean of `|φ_i|` is `σ_i`. -/
theorem phi_abs_mean (hq : ∀ i, 0 < q i ∧ q i < 1) (i : Fin n) :
    q i * |phi q i true| + (1 - q i) * |phi q i false| = sigma q i := by
  have hσ := sigma_pos hq i
  have h := hq i
  rw [phi_true, phi_false, abs_div, abs_div, abs_neg, abs_of_pos hσ,
    abs_of_pos (by linarith : 0 < 2 * (1 - q i)), abs_of_pos (by linarith : 0 < 2 * q i)]
  have h2 := sigma_sq hq i
  field_simp
  linarith

/-- The completeness relation in one coordinate. -/
theorem phi_complete (hq : ∀ i, 0 < q i ∧ q i < 1) (i : Fin n) (τ : ℝ) (b b' : Bool) :
    bitProb q i b' * (1 + τ * (phi q i b * phi q i b')) =
      τ * (if b = b' then 1 else 0) + (1 - τ) * bitProb q i b' := by
  have hσ := (sigma_pos hq i).ne'
  have h2 := sigma_sq hq i
  have h := hq i
  have ht : phi q i true * phi q i true = (1 - q i) / q i := by
    rw [phi_true, div_mul_div_comm, ← pow_two, ← pow_two, h2]
    have : q i ≠ 0 := h.1.ne'
    have : 1 - q i ≠ 0 := by linarith
    field_simp
    ring
  have hf : phi q i false * phi q i false = q i / (1 - q i) := by
    rw [phi_false, div_mul_div_comm, ← pow_two, ← pow_two, h2]
    have : q i ≠ 0 := h.1.ne'
    have : 1 - q i ≠ 0 := by linarith
    field_simp
    ring
  have htf : phi q i true * phi q i false = -1 := by
    rw [phi_true, phi_false, div_mul_div_comm, ← pow_two, h2]
    have : q i ≠ 0 := h.1.ne'
    have : 1 - q i ≠ 0 := by linarith
    field_simp
    ring
  have hft : phi q i false * phi q i true = -1 := by rw [mul_comm, htf]
  have hq0 : q i ≠ 0 := h.1.ne'
  have hq1 : 1 - q i ≠ 0 := by linarith
  rcases b with _ | _ <;> rcases b' with _ | _
  · simp only [hf, bitProb, Bool.false_eq_true, if_false, if_true]
    field_simp
    ring
  · simp only [hft, bitProb, if_true, Bool.false_eq_true, if_false]
    ring
  · simp only [htf, bitProb, Bool.false_eq_true, if_false, Bool.true_eq_false]
    ring
  · simp only [ht, bitProb, if_true]
    field_simp
    ring

/-- The kernel of the operator with eigenvalues `∏_{i ∈ S} τ_i`. -/
def kernel (q τ : Fin n → ℝ) (y y' : Cube n) : ℝ :=
  ∏ i, (τ i * (if y i = y' i then 1 else 0) + (1 - τ i) * bitProb q i (y' i))

/-- The kernel identity. -/
theorem sum_fourier_sq (hq : ∀ i, 0 < q i ∧ q i < 1) (τ : Fin n → ℝ) (f : Cube n → ℝ) :
    ∑ S : Finset (Fin n), fourier q f S ^ 2 * ∏ i ∈ S, τ i =
      ∑ y, mu q y * f y * ∑ y', kernel q τ y y' * f y' := by
  have hk : ∀ y y' : Cube n, kernel q τ y y' =
      mu q y' * ∑ S : Finset (Fin n), ∏ i ∈ S, (τ i * (phi q i (y i) * phi q i (y' i))) := by
    intro y y'
    have h1 : ∑ S : Finset (Fin n), ∏ i ∈ S, (τ i * (phi q i (y i) * phi q i (y' i))) =
        ∏ i, (1 + τ i * (phi q i (y i) * phi q i (y' i))) := by
      rw [prod_one_add, powerset_univ]
    rw [h1, mu, ← prod_mul_distrib, kernel]
    exact prod_congr rfl fun i _ => (phi_complete hq i (τ i) (y i) (y' i)).symm
  have hS : ∀ S : Finset (Fin n), fourier q f S ^ 2 * ∏ i ∈ S, τ i =
      ∑ y, ∑ y', mu q y * f y * (mu q y' * f y' *
        ∏ i ∈ S, (τ i * (phi q i (y i) * phi q i (y' i)))) := by
    intro S
    rw [pow_two, fourier, expect, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun y' _ => ?_
    rw [prod_mul_distrib, prod_mul_distrib]
    ring
  simp only [hS]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y' _ => ?_
  rw [hk, ← mul_sum, ← mul_sum]
  ring

/-- Parseval. -/
theorem parseval (hq : ∀ i, 0 < q i ∧ q i < 1) (f : Cube n → ℝ) :
    ∑ S : Finset (Fin n), fourier q f S ^ 2 = expect q fun y => f y ^ 2 := by
  have h := sum_fourier_sq hq (fun _ => 1) f
  simp only [prod_const_one, mul_one] at h
  rw [h, expect]
  refine sum_congr rfl fun y _ => ?_
  have hk : ∀ y' : Cube n, kernel q (fun _ => 1) y y' = if y = y' then 1 else 0 := by
    intro y'
    simp only [kernel, one_mul, sub_self, zero_mul, add_zero]
    split_ifs with h
    · subst h
      simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  simp only [hk, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  ring

theorem fourier_empty (f : Cube n → ℝ) : fourier q f ∅ = expect q f := by
  simp [fourier]

/-! ### Derivatives -/

/-- The derivative in the direction `i`. -/
noncomputable def deriv (f : Cube n → ℝ) (i : Fin n) (y : Cube n) : ℝ :=
  (f (Function.update y i true) - f (Function.update y i false)) / 2

theorem deriv_update (f : Cube n → ℝ) (i : Fin n) (y : Cube n) (b : Bool) :
    deriv f i (Function.update y i b) = deriv f i y := by
  simp [deriv]

theorem piecewise_singleton (i : Fin n) (x z : Cube n) :
    ({i} : Finset (Fin n)).piecewise x z = Function.update z i (x i) := by
  rw [Finset.piecewise_singleton]

/-- Integration of one coordinate. -/
theorem expect_update (i : Fin n) (h : Cube n → ℝ) :
    expect q h = expect q fun z => q i * h (Function.update z i true) +
      (1 - q i) * h (Function.update z i false) := by
  rw [expect_resample {i} h]
  congr 1
  funext z
  simp only [piecewise_singleton]
  have h1 := expect_prod (q := q) {i} fun _ b => h (Function.update z i b)
  simpa using h1

theorem prod_phi_update (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (y : Cube n) (b : Bool) :
    ∏ j ∈ S, phi q j (Function.update y i b j) = phi q i b * ∏ j ∈ S.erase i, phi q j (y j) := by
  rw [← mul_prod_erase S _ hi, Function.update_self]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- The coefficients of `f` at sets containing `i` in terms of the derivative. -/
theorem fourier_eq (hq : ∀ i, 0 < q i ∧ q i < 1) (f : Cube n → ℝ) {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ S) : fourier q f S = sigma q i * fourier q (deriv f i) (S.erase i) := by
  rw [fourier, expect_update i, fourier, ← expect_smul]
  congr 1
  funext y
  rw [prod_phi_update S i hi, prod_phi_update S i hi, deriv, phi_true, phi_false]
  have h2 := sigma_sq hq i
  have hσ := (sigma_pos hq i).ne'
  have e1 : q i * (2 * (1 - q i) / sigma q i) = sigma q i / 2 := by
    field_simp
    linarith
  have e2 : (1 - q i) * (-(2 * q i) / sigma q i) = -(sigma q i / 2) := by
    field_simp
    linarith
  linear_combination (f (Function.update y i true) * ∏ j ∈ S.erase i, phi q j (y j)) * e1 +
    (f (Function.update y i false) * ∏ j ∈ S.erase i, phi q j (y j)) * e2

/-- The derivative does not depend on its coordinate. -/
theorem fourier_deriv_eq_zero (f : Cube n → ℝ) {T : Finset (Fin n)} {i : Fin n} (hi : i ∈ T) :
    fourier q (deriv f i) T = 0 := by
  rw [fourier, expect_update i]
  have h : ∀ y : Cube n, q i * (deriv f i (Function.update y i true) *
      ∏ j ∈ T, phi q j (Function.update y i true j)) +
      (1 - q i) * (deriv f i (Function.update y i false) *
      ∏ j ∈ T, phi q j (Function.update y i false j)) = 0 := by
    intro y
    rw [prod_phi_update T i hi, prod_phi_update T i hi, deriv_update, deriv_update]
    linear_combination (deriv f i y * ∏ j ∈ T.erase i, phi q j (y j)) * phi_mean (q := q) i
  simp only [h]
  exact expect_const 0

/-- Sums over the sets containing `i`. -/
theorem sum_mem_erase (i : Fin n) (F : Finset (Fin n) → ℝ) (hF : ∀ T, i ∈ T → F T = 0) :
    ∑ S : Finset (Fin n) with i ∈ S, F (S.erase i) = ∑ T : Finset (Fin n), F T := by
  have h1 : ∑ T : Finset (Fin n), F T = ∑ T : Finset (Fin n) with i ∉ T, F T := by
    rw [sum_filter]
    refine sum_congr rfl fun T _ => ?_
    split_ifs with h
    · exact hF T h
    · rfl
  rw [h1]
  refine sum_nbij' (fun S => S.erase i) (fun T => insert i T) ?_ ?_ ?_ ?_ ?_
  · intro S _
    simp
  · intro T _
    simp
  · intro S hS
    exact insert_erase (mem_filter.1 hS).2
  · intro T hT
    exact erase_insert (mem_filter.1 hT).2
  · intro S _
    rfl

/-- The weight on the sets that contain `i`, with damping. -/
theorem sum_mem_fourier (hq : ∀ i, 0 < q i ∧ q i < 1) (f : Cube n → ℝ) (i : Fin n)
    (τ : Fin n → ℝ) :
    ∑ S : Finset (Fin n) with i ∈ S, fourier q f S ^ 2 * ∏ j ∈ S.erase i, τ j =
      sigma q i ^ 2 * ∑ T : Finset (Fin n), fourier q (deriv f i) T ^ 2 * ∏ j ∈ T, τ j := by
  rw [← sum_mem_erase i (fun T => fourier q (deriv f i) T ^ 2 * ∏ j ∈ T, τ j) fun T hT => by
    rw [fourier_deriv_eq_zero f hT]; ring]
  rw [mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [fourier_eq hq f (mem_filter.1 hS).2]
  ring

/-- The weight on the sets of size at least two that contain `i`. -/
theorem sum_mem_two (hq : ∀ i, 0 < q i ∧ q i < 1) (f : Cube n → ℝ) (i : Fin n) :
    ∑ S : Finset (Fin n) with i ∈ S ∧ 2 ≤ #S, fourier q f S ^ 2 =
      sigma q i ^ 2 * ((expect q fun y => deriv f i y ^ 2) - expect q (deriv f i) ^ 2) := by
  have h1 := sum_mem_fourier hq f i fun _ => 1
  simp only [prod_const_one, mul_one] at h1
  rw [parseval hq] at h1
  have h2 : ∑ S : Finset (Fin n) with i ∈ S, fourier q f S ^ 2 =
      fourier q f {i} ^ 2 + ∑ S : Finset (Fin n) with i ∈ S ∧ 2 ≤ #S, fourier q f S ^ 2 := by
    have e : (univ.filter fun S : Finset (Fin n) => i ∈ S) =
        insert {i} (univ.filter fun S : Finset (Fin n) => i ∈ S ∧ 2 ≤ #S) := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · intro hi
        by_cases h : 2 ≤ #S
        · exact Or.inr ⟨hi, h⟩
        · left
          have hc : #S ≤ 1 := by omega
          have hpos : 0 < #S := card_pos.2 ⟨i, hi⟩
          obtain ⟨a, ha⟩ := card_eq_one.1 (by omega : #S = 1)
          subst ha
          rw [mem_singleton.1 hi]
      · rintro (rfl | ⟨hi, -⟩)
        · exact mem_singleton_self i
        · exact hi
    rw [e, sum_insert]
    simp
  have h3 : fourier q f {i} = sigma q i * expect q (deriv f i) := by
    rw [fourier_eq hq f (mem_singleton_self i), erase_singleton, fourier_empty]
  rw [h2, h3] at h1
  linarith

end ThresholdEntropy
