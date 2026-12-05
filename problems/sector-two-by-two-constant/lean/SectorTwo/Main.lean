import SectorTwo.Statement

set_option autoImplicit false

namespace SectorTwo

open Real

/-- Odd differences of powers grow at least linearly. -/
theorem pow_sub_pow_ge {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (m : ℕ) :
    2 * m * δ ≤ (1 + δ) ^ m - (1 - δ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ha : 1 + (m : ℝ) * δ ≤ (1 + δ) ^ m := one_add_mul_le_pow (by linarith) m
    have hb : 1 + (m : ℝ) * (-δ) ≤ (1 + -δ) ^ m := one_add_mul_le_pow (by linarith) m
    rw [← sub_eq_add_neg] at hb
    push_cast
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add ha hb) h0]

/-- The elementary trigonometric estimate. -/
theorem sin_sq_le {α : ℝ} (h0 : 0 < α) (h1 : α < π / 4) :
    sin α ^ 2 * (1 + 8 * α ^ 2 / π ^ 2) ≤ 12 * α ^ 2 / π ^ 2 := by
  have hπ := pi_pos
  have hπ2 : 0 < π ^ 2 := by positivity
  have hs0 : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi h0.le (by linarith)
  by_cases hα : α ≤ 33 / 64
  · have hs : sin α ≤ α := sin_le h0.le
    have hs2 : sin α ^ 2 ≤ α ^ 2 := by nlinarith
    have hpi : π ^ 2 ≤ 3.1416 ^ 2 := by nlinarith [pi_lt_d4]
    rw [le_div_iff₀ hπ2]
    have e : sin α ^ 2 * (1 + 8 * α ^ 2 / π ^ 2) * π ^ 2 = sin α ^ 2 * (π ^ 2 + 8 * α ^ 2) := by
      field_simp
    rw [e]
    have : π ^ 2 + 8 * α ^ 2 ≤ 12 := by nlinarith
    nlinarith [mul_le_mul hs2 this (by positivity) (by positivity)]
  · push Not at hα
    set ε : ℝ := π / 2 - 2 * α with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    have hε1 : ε < 0.54 := by rw [hε]; nlinarith [pi_lt_d4]
    have hcos : sin α ^ 2 = (1 - sin ε) / 2 := by
      rw [hε, sin_pi_div_two_sub, cos_two_mul, cos_sq']
      ring
    have hsin : ε - ε ^ 3 / 4 < sin ε := by
      have := sin_gt_sub_cube hε0
      have := pow_pos hε0 3
      linarith
    have hα' : α = π / 4 - ε / 2 := by rw [hε]; ring
    rw [hcos, le_div_iff₀ hπ2]
    have e : (1 - sin ε) / 2 * (1 + 8 * α ^ 2 / π ^ 2) * π ^ 2 =
        (1 - sin ε) / 2 * (π ^ 2 + 8 * α ^ 2) := by
      field_simp
    rw [e]
    have hle : (1 - sin ε) / 2 * (π ^ 2 + 8 * α ^ 2) ≤
        (1 - (ε - ε ^ 3 / 4)) / 2 * (π ^ 2 + 8 * α ^ 2) := by
      refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine hle.trans ?_
    rw [hα']
    have h3 := pi_gt_d4
    have h4 := pi_lt_d4
    have hG : 0 ≤ (1 - ε ^ 2 / 4) * (3 / 4 * π ^ 2 - π * ε + ε ^ 2) - 2 * π + 2 * ε := by
      have e1 : 3 / 4 * π ^ 2 - 2 * π ≥ 1.118 := by nlinarith
      have e2 : 3 / 4 * π ^ 2 - π * ε + ε ^ 2 ≤ 7.7 := by nlinarith
      have e3 : ε ^ 2 * (3 / 4 * π ^ 2 - π * ε + ε ^ 2) ≤ ε ^ 2 * 7.7 :=
        mul_le_mul_of_nonneg_left e2 (by positivity)
      nlinarith
    nlinarith [mul_nonneg hε0.le hG]

/-- The elementary estimate of the exponential. -/
theorem three_lt {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    3 < ((2 : ℝ) ^ (1 - δ)) ^ 2 * (1 + 2 * δ ^ 2) := by
  have h2 : ((2 : ℝ) ^ (1 - δ)) ^ 2 = 2 * exp (log 2 * (1 - 2 * δ)) := by
    rw [← rpow_natCast ((2 : ℝ) ^ (1 - δ)) 2, ← rpow_mul (by norm_num),
      show (1 - δ) * ((2 : ℕ) : ℝ) = 1 + (1 - 2 * δ) by push_cast; ring,
      rpow_add (by norm_num), rpow_one, rpow_def_of_pos (by norm_num)]
  have hl := log_two_gt_d9
  set x : ℝ := log 2 * (1 - 2 * δ) with hx
  have hx0 : 0 ≤ x := mul_nonneg (by linarith) (by linarith)
  have hx1 : 0.693 * (1 - 2 * δ) ≤ x := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hexp := quadratic_le_exp_of_nonneg hx0
  rw [h2]
  have h5 : 1 + 0.693 * (1 - 2 * δ) + (0.693 * (1 - 2 * δ)) ^ 2 / 2 ≤ exp x := by
    have : (0.693 * (1 - 2 * δ)) ^ 2 ≤ x ^ 2 := by
      apply pow_le_pow_left₀ _ hx1
      nlinarith
    linarith
  have h6 : 0 < 1 + 2 * δ ^ 2 := by positivity
  have h7 : 3 < 2 * (1 + 0.693 * (1 - 2 * δ) + (0.693 * (1 - 2 * δ)) ^ 2 / 2) *
      (1 + 2 * δ ^ 2) := by
    obtain ⟨ε, hε, rfl⟩ : ∃ ε : ℝ, 0 < ε ∧ δ = 1 / 2 - ε := ⟨1 / 2 - δ, by linarith, by ring⟩
    have e : 2 * (1 + 0.693 * (1 - 2 * (1 / 2 - ε)) + (0.693 * (1 - 2 * (1 / 2 - ε))) ^ 2 / 2) *
        (1 + 2 * (1 / 2 - ε) ^ 2) = 3 + 0.158 * ε + (3 * (0.693 ^ 2 * 2) + 4 - 4 * 1.386) * ε ^ 2 +
          (4 * 1.386 - 4 * (0.693 ^ 2 * 2)) * ε ^ 3 + 4 * (0.693 ^ 2 * 2) * ε ^ 4 := by
      ring
    rw [e]
    have e2 := pow_pos hε 2
    have e3 := pow_pos hε 3
    have e4 := pow_pos hε 4
    norm_num
    nlinarith
  calc (3 : ℝ) < _ := h7
    _ ≤ 2 * exp x * (1 + 2 * δ ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ h6.le
      linarith

/-- The main inequality, by the signs of the Taylor coefficients. -/
theorem taylor_sign {δ s u X : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) (hu : 0 < u)
    (hu2 : 3 ≤ u ^ 2 * (1 + 2 * δ ^ 2)) (hu3 : 5 ≤ 3 * u ^ 2) (hs : s ≤ u * δ) (hX : 0 < X) :
    2 * s * sinh X ≤ sinh (δ * X) * ((u - 1 / u) * cosh X + (u + 1 / u)) := by
  have hp : 0 ≤ u - 1 / u := by
    rw [sub_nonneg, div_le_iff₀ hu]
    nlinarith
  have hq : 0 ≤ u + 1 / u := by positivity
  have hiu : u * (1 / u) = 1 := by field_simp
  have hsum := ((((hasSum_sinh ((1 + δ) * X)).sub (hasSum_sinh ((1 - δ) * X))).mul_left
    ((u - 1 / u) / 2)).add ((hasSum_sinh (δ * X)).mul_left (u + 1 / u))).sub
      ((hasSum_sinh X).mul_left (2 * s))
  have hval : (u - 1 / u) / 2 * (sinh ((1 + δ) * X) - sinh ((1 - δ) * X)) +
      (u + 1 / u) * sinh (δ * X) - 2 * s * sinh X =
        sinh (δ * X) * ((u - 1 / u) * cosh X + (u + 1 / u)) - 2 * s * sinh X := by
    rw [add_mul, sub_mul, one_mul, sinh_add, sinh_sub]
    ring
  rw [hval] at hsum
  have hnn := hsum.nonneg ?_
  · linarith
  intro k
  have hterm : (u - 1 / u) / 2 * (((1 + δ) * X) ^ (2 * k + 1) / (2 * k + 1).factorial -
      ((1 - δ) * X) ^ (2 * k + 1) / (2 * k + 1).factorial) +
      (u + 1 / u) * ((δ * X) ^ (2 * k + 1) / (2 * k + 1).factorial) -
        2 * s * (X ^ (2 * k + 1) / (2 * k + 1).factorial) =
      X ^ (2 * k + 1) / (2 * k + 1).factorial * ((u - 1 / u) / 2 *
        ((1 + δ) ^ (2 * k + 1) - (1 - δ) ^ (2 * k + 1)) + (u + 1 / u) * δ ^ (2 * k + 1) -
          2 * s) := by
    rw [mul_pow, mul_pow, mul_pow]
    ring
  rw [hterm]
  refine mul_nonneg (by positivity) ?_
  match k with
  | 0 =>
    norm_num
    nlinarith
  | 1 =>
    norm_num
    have h2 : 0 ≤ δ * (1 / u) * (u ^ 2 * (1 + 2 * δ ^ 2) - 3) :=
      mul_nonneg (by positivity) (by linarith)
    have h3 : δ * (1 / u) * (u ^ 2 * (1 + 2 * δ ^ 2) - 3) =
        δ * (u * (1 + 2 * δ ^ 2)) - 3 * δ * (1 / u) := by
      field_simp
    rw [h3] at h2
    have h4 : u⁻¹ = 1 / u := inv_eq_one_div u
    simp only [h4]
    nlinarith
  | k + 2 =>
    have h2 := pow_sub_pow_ge h0.le h1 (2 * (k + 2) + 1)
    have h3 : 10 * δ ≤ (1 + δ) ^ (2 * (k + 2) + 1) - (1 - δ) ^ (2 * (k + 2) + 1) := by
      refine le_trans ?_ h2
      push_cast
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have h4 : 0 ≤ (u + 1 / u) * δ ^ (2 * (k + 2) + 1) := by positivity
    have h5 : (u - 1 / u) / 2 * (10 * δ) ≤ (u - 1 / u) / 2 *
        ((1 + δ) ^ (2 * (k + 2) + 1) - (1 - δ) ^ (2 * (k + 2) + 1)) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have h6 : 0 ≤ δ * (1 / u) * (3 * u ^ 2 - 5) := mul_nonneg (by positivity) (by linarith)
    have h7 : δ * (1 / u) * (3 * u ^ 2 - 5) = 3 * δ * u - 5 * δ * (1 / u) := by
      field_simp
    rw [h7] at h6
    nlinarith

/-- The bound for the function of the source. -/
theorem phi_le {α y : ℝ} (h0 : 0 < α) (h1 : α < π / 4) (hy : 0 < y) : phi α y ≤ bound α := by
  have hπ := pi_pos
  set δ : ℝ := 2 * α / π with hδ
  set u : ℝ := bound α with hu
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 / 2 := by
    rw [hδ, div_lt_iff₀ hπ]
    linarith
  have hden : 1 + 8 * α ^ 2 / π ^ 2 = 1 + 2 * δ ^ 2 := by
    rw [hδ]
    field_simp
    ring
  have hd : 0 < 1 + 2 * δ ^ 2 := by positivity
  have hu2 : u ^ 2 = 3 / (1 + 2 * δ ^ 2) := by
    rw [hu, bound, hden, sq_sqrt (by positivity)]
  have hupos : 0 < u := by
    rw [hu, bound, hden]
    positivity
  have hu3 : u ^ 2 * (1 + 2 * δ ^ 2) = 3 := by
    rw [hu2]
    field_simp
  have hu4 : 2 ≤ u ^ 2 := by nlinarith
  have hs0 : 0 < sin α := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hs : sin α ≤ u * δ := by
    have h2 := sin_sq_le h0 h1
    rw [hden, show 12 * α ^ 2 / π ^ 2 = 3 * δ ^ 2 by rw [hδ]; field_simp; ring] at h2
    have h3 : sin α ^ 2 ≤ (u * δ) ^ 2 := by
      rw [mul_pow, hu2, div_mul_eq_mul_div, le_div_iff₀ hd]
      exact h2
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h3 (by positivity))
  set x : ℝ := π * y / 4 with hx
  have hx0 : 0 < x := by positivity
  have hδx : δ * (2 * x) = α * y := by
    rw [hδ, hx]
    field_simp
    ring
  have hkey := taylor_sign hδ0 (by linarith) hupos hu3.ge (by linarith) hs
    (show 0 < 2 * x by linarith)
  rw [hδx, sinh_two_mul, cosh_two_mul] at hkey
  have hS : 0 < sinh (α * y) := sinh_pos_iff.2 (by positivity)
  have hc : 0 < cosh x := cosh_pos x
  have hσ : 0 < sinh x := sinh_pos_iff.2 hx0
  have hcs : cosh x ^ 2 = sinh x ^ 2 + 1 := cosh_sq x
  have hK : 2 * u * sin α * sinh x * cosh x ≤
      sinh (α * y) * (u ^ 2 * cosh x ^ 2 - sinh x ^ 2) := by
    have e : sinh (α * y) * (u ^ 2 * cosh x ^ 2 - sinh x ^ 2) = u / 2 * (sinh (α * y) *
        ((u - 1 / u) * (cosh x ^ 2 + sinh x ^ 2) + (u + 1 / u))) := by
      have hone : (u + 1 / u) = (u + 1 / u) * (cosh x ^ 2 - sinh x ^ 2) := by
        rw [hcs]
        ring
      rw [hone]
      field_simp
      ring
    rw [e]
    have h2 := mul_le_mul_of_nonneg_left hkey (show 0 ≤ u / 2 by positivity)
    refine le_trans (le_of_eq ?_) h2
    ring
  have hpos : 0 ≤ u * sinh (α * y) * cosh x - sin α * sinh x := by
    have h2 : 2 * u * sin α * sinh x * cosh x ≤ sinh (α * y) * (u ^ 2 * cosh x ^ 2) := by
      refine hK.trans (mul_le_mul_of_nonneg_left ?_ hS.le)
      linarith [sq_nonneg (sinh x)]
    have h3 : 0 ≤ (u * cosh x) * (u * sinh (α * y) * cosh x - 2 * (sin α * sinh x)) := by
      refine le_trans (sub_nonneg.2 h2) (le_of_eq ?_)
      ring
    have h4 := (mul_nonneg_iff_of_pos_left (by positivity)).1 h3
    have h5 : 0 ≤ sin α * sinh x := by positivity
    linarith
  have hroot : √(sin α ^ 2 + sinh (α * y) ^ 2) * sinh x ≤
      u * sinh (α * y) * cosh x - sin α * sinh x := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ hpos)
    rw [mul_pow, sq_sqrt (by positivity)]
    have h2 := mul_le_mul_of_nonneg_left hK hS.le
    nlinarith
  rw [phi, ← hx, tanh_eq_sinh_div_cosh, div_mul_div_comm, div_le_iff₀ (by positivity)]
  linarith

theorem main : Statement := by
  intro α h0 h1
  have hπ := pi_pos
  have hδ0 : 0 < 2 * α / π := by positivity
  have hδ1 : 2 * α / π < 1 / 2 := by
    rw [div_lt_iff₀ hπ]
    linarith
  have hb : bound α < (2 : ℝ) ^ (1 - 2 * α / π) := by
    have h2 := three_lt hδ0 hδ1
    have hden : 1 + 8 * α ^ 2 / π ^ 2 = 1 + 2 * (2 * α / π) ^ 2 := by
      field_simp
      ring
    rw [bound, sqrt_lt' (by positivity), hden, div_lt_iff₀ (by positivity)]
    exact h2
  have hle : ∀ y : ℝ, 0 < y → phi α y ≤ bound α := fun y hy => phi_le h0 h1 hy
  have hbdd : bound α ∈ upperBounds (phi α '' Set.Ioi 0) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hle y hy
  have hne : (phi α '' Set.Ioi 0).Nonempty := ⟨phi α 1, 1, Set.mem_Ioi.2 one_pos, rfl⟩
  exact ⟨hle, hb, ⟨_, hbdd⟩, (csSup_le hne hbdd).trans_lt hb⟩

end SectorTwo
