import CompletionThreshold.Core

set_option autoImplicit false

/-!
# The objective along lines
-/

namespace CompletionThreshold

open Filter Topology

section Line

variable {ι : Type*} [Fintype ι]

/-- The objective with general weights. -/
def energy (c : ι → ι → ℝ) (b u : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, c i j * (u i * u j - b i * b j) ^ 2

/-- The first derivative in the direction `v`. -/
def first (c : ι → ι → ℝ) (b u v : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, c i j * (2 * (u i * u j - b i * b j) * (u i * v j + u j * v i))

/-- Half of the second derivative in the direction `v`. -/
def second (c : ι → ι → ℝ) (b u v : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, c i j * ((u i * v j + u j * v i) ^ 2 + 2 * (u i * u j - b i * b j) * (v i * v j))

/-- The coefficient of the third order. -/
def third (c : ι → ι → ℝ) (u v : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, c i j * (2 * (u i * v j + u j * v i) * (v i * v j))

/-- The coefficient of the fourth order. -/
def fourth (c : ι → ι → ℝ) (v : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, c i j * (v i * v j) ^ 2

variable (c : ι → ι → ℝ) (b u v : ι → ℝ)

theorem energy_line (t : ℝ) : energy c b (u + t • v) = energy c b u + t * first c b u v +
    t ^ 2 * second c b u v + t ^ 3 * third c u v + t ^ 4 * fourth c v := by
  simp only [energy, first, second, third, fourth, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem deriv_poly (a₀ a₁ a₂ a₃ a₄ : ℝ) :
    deriv (fun t : ℝ => a₀ + t * a₁ + t ^ 2 * a₂ + t ^ 3 * a₃ + t ^ 4 * a₄) =
      fun t : ℝ => a₁ + t * (2 * a₂) + t ^ 2 * (3 * a₃) + t ^ 3 * (4 * a₄) := by
  funext t
  have h1 : HasDerivAt (fun t : ℝ => a₀ + t * a₁ + t ^ 2 * a₂ + t ^ 3 * a₃ + t ^ 4 * a₄)
      (0 + 1 * a₁ + (2 : ℕ) * t ^ 1 * a₂ + (3 : ℕ) * t ^ 2 * a₃ + (4 : ℕ) * t ^ 3 * a₄) t :=
    ((((hasDerivAt_const t a₀).add ((hasDerivAt_id t).mul_const a₁)).add
      ((hasDerivAt_pow 2 t).mul_const a₂)).add ((hasDerivAt_pow 3 t).mul_const a₃)).add
        ((hasDerivAt_pow 4 t).mul_const a₄)
  rw [h1.deriv]
  push_cast
  ring

theorem deriv_energy_line : deriv (fun t : ℝ => energy c b (u + t • v)) 0 = first c b u v := by
  simp only [energy_line]
  rw [deriv_poly]
  simp

theorem deriv_deriv_energy_line :
    deriv (deriv fun t : ℝ => energy c b (u + t • v)) 0 = 2 * second c b u v := by
  simp only [energy_line]
  rw [deriv_poly]
  have := congrFun (deriv_poly (first c b u v) (2 * second c b u v) (3 * third c u v)
    (4 * fourth c v) 0) 0
  simp only [mul_zero, add_zero] at this
  rw [this]
  simp

/-- The first derivative for symmetric weights. -/
theorem first_eq (hc : ∀ i j, c i j = c j i) :
    first c b u v = 4 * ∑ i, v i * ∑ j, c i j * ((u i * u j - b i * b j) * u j) := by
  have h1 : first c b u v = ∑ i, ∑ j, 2 * (v i * (c i j * ((u i * u j - b i * b j) * u j))) +
      ∑ i, ∑ j, 2 * (v j * (c j i * ((u j * u i - b j * b i) * u i))) := by
    rw [first, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc j i]
    ring
  rw [h1, Finset.sum_comm (f := fun i j => 2 * (v j * (c j i * ((u j * u i - b j * b i) * u i))))]
  simp only [← Finset.mul_sum]
  ring

/-- A critical point with a positive definite second derivative is a local minimum. -/
theorem isLocalMin_of_second (hc : ∀ i j, 0 ≤ c i j) (h1 : ∀ v, first c b u v = 0) {κ : ℝ}
    (hκ : 0 < κ) (h2 : ∀ v, κ * ∑ i, v i ^ 2 ≤ second c b u v) : IsLocalMin (energy c b) u := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 4 * ∑ i, ∑ j, c i j * (|u i| + |u j|) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hc i j) (by positivity))
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ M * δ ≤ κ := by
    refine ⟨κ / (M + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  refine Metric.eventually_nhds_iff.2 ⟨δ, hδ0, fun y hy => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, v = y - u := ⟨_, rfl⟩
  have hvδ : ∀ i, |v i| ≤ δ := fun i => by
    rw [hv, Pi.sub_apply, ← Real.dist_eq]
    exact (dist_le_pi_dist y u i).trans hy.le
  have hy' : y = u + (1 : ℝ) • v := by rw [hv, one_smul, add_sub_cancel]
  rw [hy', energy_line, h1]
  have h4 : 0 ≤ fourth c v := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hc i j) (sq_nonneg _)
  have h3 : |third c u v| ≤ M * δ * ∑ i, v i ^ 2 := by
    have hterm : ∀ i j, |c i j * (2 * (u i * v j + u j * v i) * (v i * v j))| ≤
        4 * (c i j * (|u i| + |u j|)) * (δ * ∑ k, v k ^ 2) := by
      intro i j
      have hsq : ∀ i, v i ^ 2 ≤ ∑ k, v k ^ 2 := fun i =>
        Finset.single_le_sum (f := fun k => v k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
      have hS0 : 0 ≤ ∑ k, v k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
      have hvv : ∀ i j, |v i| * (|v i| * |v j|) ≤ δ * ∑ k, v k ^ 2 := fun i j => by
        have e1 : |v i| * (|v i| * |v j|) = |v j| * v i ^ 2 := by
          rw [← sq_abs (v i)]
          ring
        rw [e1]
        exact mul_le_mul (hvδ j) (hsq i) (sq_nonneg _) hδ0.le
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hc i j), abs_two]
      have e2 : |u i * v j + u j * v i| ≤ |u i| * |v j| + |u j| * |v i| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
      have e3 : |u i * v j + u j * v i| * (|v i| * |v j|) ≤
          (|u i| + |u j|) * (δ * ∑ k, v k ^ 2) := by
        refine (mul_le_mul_of_nonneg_right e2 (by positivity)).trans ?_
        have e4 : |u i| * (|v j| * (|v j| * |v i|)) ≤ |u i| * (δ * ∑ k, v k ^ 2) :=
          mul_le_mul_of_nonneg_left (hvv j i) (abs_nonneg _)
        have e5 : |u j| * (|v i| * (|v i| * |v j|)) ≤ |u j| * (δ * ∑ k, v k ^ 2) :=
          mul_le_mul_of_nonneg_left (hvv i j) (abs_nonneg _)
        linarith
      have e6 : 0 ≤ (|u i| + |u j|) * (δ * ∑ k, v k ^ 2) := by positivity
      calc c i j * (2 * |u i * v j + u j * v i| * (|v i| * |v j|))
          = c i j * (2 * (|u i * v j + u j * v i| * (|v i| * |v j|))) := by ring
        _ ≤ c i j * (4 * ((|u i| + |u j|) * (δ * ∑ k, v k ^ 2))) :=
          mul_le_mul_of_nonneg_left (by linarith) (hc i j)
        _ = 4 * (c i j * (|u i| + |u j|)) * (δ * ∑ k, v k ^ 2) := by ring
    rw [third]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)).trans
        (le_of_eq ?_))
    rw [hM]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have h5 := (abs_le.1 h3).1
  have h6 : M * δ * ∑ i, v i ^ 2 ≤ κ * ∑ i, v i ^ 2 :=
    mul_le_mul_of_nonneg_right hδ (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have h7 := h2 v
  linarith

end Line

end CompletionThreshold
