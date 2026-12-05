import KalmanPeriodThree.Threshold

set_option autoImplicit false

/-!
# The orbit at `κ* = 73/34`

* `phiStar x = (73/34) · min (max (x - 2166) 0) 3774`, slope-restricted in `[0, κ]` for every
  `κ ≥ 73/34` (`slopeRestricted_phiStar`).
* `orbitX = (2166, -4383, 5940)`, `orbitY = (0, 0, 8103)` on `ZMod 3`: a `3`-periodic solution
  (`orbit_periodic`, `orbit_phi`).
* `inputStar`, `respE₁`, `respE₂`: the input `(-2970, 1674, 0, 0, …)` moves the zero state onto
  the orbit at time `2`; the response is the orbit from then on (`resp_loop`).
-/

namespace KalmanPeriodThree

/-- The clipped ramp of slope `73/34`. -/
noncomputable def phiStar (x : ℝ) : ℝ := 73 / 34 * min (max (x - 2166) 0) 3774

theorem clip_mono_lip {a b : ℝ} (hab : a < b) :
    0 ≤ min (max (b - 2166) 0) 3774 - min (max (a - 2166) 0) 3774 ∧
      min (max (b - 2166) 0) 3774 - min (max (a - 2166) 0) 3774 ≤ b - a := by
  constructor
  · have : min (max (a - 2166) 0) 3774 ≤ min (max (b - 2166) 0) 3774 :=
      min_le_min_right _ (max_le_max_right _ (by linarith))
    linarith
  · simp only [min_def, max_def]
    split_ifs <;> linarith

theorem slopeRestricted_phiStar {κ : ℝ} (hκ : 73 / 34 ≤ κ) : SlopeRestricted κ phiStar := by
  refine ⟨by norm_num [phiStar], fun a b hab => ?_⟩
  obtain ⟨h1, h2⟩ := clip_mono_lip hab
  simp only [phiStar]
  constructor
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right hκ (sub_nonneg.2 hab.le)]

/-- `x` on the orbit. -/
noncomputable def orbitX (s : ZMod 3) : ℝ :=
  if s = 0 then 2166 else if s = 1 then -4383 else 5940

/-- `y` on the orbit. -/
noncomputable def orbitY (s : ZMod 3) : ℝ := if s = 2 then 8103 else 0

theorem orbitX_vals : orbitX 0 = 2166 ∧ orbitX 1 = -4383 ∧ orbitX 2 = 5940 := by
  refine ⟨by simp [orbitX], by simp [orbitX], ?_⟩
  simp only [orbitX]
  rw [if_neg (by decide), if_neg (by decide)]

theorem orbitY_vals : orbitY 0 = 0 ∧ orbitY 1 = 0 ∧ orbitY 2 = 8103 := by
  refine ⟨?_, ?_, by simp [orbitY]⟩
  · simp only [orbitY]; rw [if_neg (by decide)]
  · simp only [orbitY]; rw [if_neg (by decide)]

theorem orbit_periodic : G1Periodic orbitY orbitX := by
  obtain ⟨x0, x1, x2⟩ := orbitX_vals
  obtain ⟨y0, y1, y2⟩ := orbitY_vals
  refine G1Periodic.of_eqs ?_ ?_ ?_
  · rw [x0, x2, x1, y2, y1]; norm_num
  · rw [x1, x0, x2, y0, y2]; norm_num
  · rw [x2, x1, x0, y1, y0]; norm_num

theorem orbit_phi (s : ZMod 3) : orbitY s = phiStar (orbitX s) := by
  obtain ⟨x0, x1, x2⟩ := orbitX_vals
  obtain ⟨y0, y1, y2⟩ := orbitY_vals
  rcases zmod3_cases s with rfl | rfl | rfl
  · rw [x0, y0]; norm_num [phiStar]
  · rw [x1, y1]; norm_num [phiStar]
  · rw [x2, y2]; norm_num [phiStar]

theorem orbitY_ne : orbitY ≠ 0 := by
  intro h
  have := congrFun h 2
  rw [orbitY_vals.2.2] at this
  norm_num at this

/-- The input: two samples, then zero. -/
noncomputable def inputStar (t : ℕ) : ℝ :=
  if t = 0 then -2970 else if t = 1 then 1674 else 0

/-- `e₂` of the response. -/
noncomputable def respE₂ (t : ℕ) : ℝ :=
  if t = 0 then 0 else if t = 1 then -3267 else orbitX (t : ZMod 3)

/-- `e₁` of the response. -/
noncomputable def respE₁ (t : ℕ) : ℝ :=
  if t = 0 then -2970 else if t = 1 then 1674 else orbitY (t : ZMod 3)

theorem cast_add_three (t : ℕ) : ((t + 3 : ℕ) : ZMod 3) = (t : ZMod 3) := by
  push_cast
  rw [show (3 : ZMod 3) = 0 from rfl, add_zero]

theorem resp_loop : Loop phiStar inputStar 0 respE₁ respE₂ := by
  obtain ⟨x0, x1, x2⟩ := orbitX_vals
  obtain ⟨y0, y1, y2⟩ := orbitY_vals
  refine ⟨⟨by simp [respE₂], by norm_num [respE₂, respE₁], fun t => ?_⟩, fun t => ?_⟩
  · simp only [Pi.zero_apply, sub_zero]
    match t with
    | 0 =>
      simp only [respE₂, respE₁]
      norm_num
      rw [x2]; norm_num
    | 1 =>
      simp only [respE₂, respE₁]
      norm_num
      have o3 : orbitX 3 = 2166 := by rw [show (3 : ZMod 3) = 0 from rfl, x0]
      rw [o3, x2, y2]
      norm_num
    | n + 2 =>
      simp only [respE₂, respE₁, show n + 2 + 2 ≠ 0 by omega, show n + 2 + 2 ≠ 1 by omega,
        show n + 2 + 1 ≠ 0 by omega, show n + 2 + 1 ≠ 1 by omega, show n + 2 ≠ 0 by omega,
        show n + 2 ≠ 1 by omega, if_false]
      have h := orbit_periodic ((n + 2 + 2 : ℕ) : ZMod 3)
      have c1 : ((n + 2 + 2 : ℕ) : ZMod 3) - 1 = ((n + 2 + 1 : ℕ) : ZMod 3) := by push_cast; ring
      have c2 : ((n + 2 + 2 : ℕ) : ZMod 3) - 2 = ((n + 2 : ℕ) : ZMod 3) := by push_cast; ring
      rw [c1, c2] at h
      exact h
  · match t with
    | 0 => simp [respE₁, respE₂, inputStar, phiStar]
    | 1 => norm_num [respE₁, respE₂, inputStar, phiStar]
    | n + 2 =>
      simp only [respE₂, respE₁, inputStar, show n + 2 ≠ 0 by omega, show n + 2 ≠ 1 by omega,
        if_false, zero_add]
      exact orbit_phi _

theorem resp_periodic (t : ℕ) (ht : 2 ≤ t) :
    respE₁ (t + 3) = respE₁ t ∧ respE₂ (t + 3) = respE₂ t := by
  constructor
  · simp only [respE₁]
    rw [if_neg (show t + 3 ≠ 0 by omega), if_neg (show t + 3 ≠ 1 by omega),
      if_neg (show t ≠ 0 by omega), if_neg (show t ≠ 1 by omega), cast_add_three]
  · simp only [respE₂]
    rw [if_neg (show t + 3 ≠ 0 by omega), if_neg (show t + 3 ≠ 1 by omega),
      if_neg (show t ≠ 0 by omega), if_neg (show t ≠ 1 by omega), cast_add_three]

theorem respE₁_mod (k : ℕ) : respE₁ (3 * k + 2) = 8103 := by
  simp only [respE₁, show 3 * k + 2 ≠ 0 by omega, show 3 * k + 2 ≠ 1 by omega, if_false]
  have : ((3 * k + 2 : ℕ) : ZMod 3) = 2 := by
    push_cast; rw [show (3 : ZMod 3) = 0 from rfl]; ring
  rw [this, orbitY_vals.2.2]

theorem energy_nonneg (N : ℕ) (f : ℕ → ℝ) : 0 ≤ energy N f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_resp (k : ℕ) : (k : ℝ) * 8103 ^ 2 ≤ energy (3 * k + 2) respE₁ := by
  induction k with
  | zero => simpa using energy_nonneg 2 respE₁
  | succ k ih =>
    have e : energy (3 * (k + 1) + 2) respE₁ = energy (3 * k + 2) respE₁ +
        respE₁ (3 * k + 2) ^ 2 + respE₁ (3 * k + 3) ^ 2 + respE₁ (3 * k + 4) ^ 2 := by
      simp only [energy, show 3 * (k + 1) + 2 = 3 * k + 2 + 1 + 1 + 1 by ring,
        Finset.sum_range_succ]
    rw [e, respE₁_mod]
    push_cast
    nlinarith [sq_nonneg (respE₁ (3 * k + 3)), sq_nonneg (respE₁ (3 * k + 4))]

theorem energy_input (N : ℕ) : energy (N + 2) inputStar = 2970 ^ 2 + 1674 ^ 2 := by
  induction N with
  | zero => norm_num [energy, Finset.sum_range_succ, inputStar]
  | succ n ih =>
    rw [show n + 1 + 2 = n + 2 + 1 by ring, energy, Finset.sum_range_succ, ← energy, ih]
    simp [inputStar]

theorem energy_zero (N : ℕ) : energy N (0 : ℕ → ℝ) = 0 := by simp [energy]

theorem resp_unbounded : ¬ ∃ R : ℝ, ∀ N : ℕ, energy N respE₁ ≤ R := by
  rintro ⟨R, hR⟩
  obtain ⟨k, hk⟩ := exists_nat_gt R
  have h1 := energy_resp k
  have h2 := hR (3 * k + 2)
  nlinarith

theorem not_bounded_phiStar : ¬ Bounded phiStar := by
  rintro ⟨γ, β, h⟩
  set C := γ * Real.sqrt (2970 ^ 2 + 1674 ^ 2) + β
  obtain ⟨k, hk⟩ := exists_nat_gt (C ^ 2)
  have hb := h inputStar 0 respE₁ respE₂ resp_loop (3 * k + 2)
  rw [energy_input, energy_zero, add_zero] at hb
  have hE : (k : ℝ) * 8103 ^ 2 ≤ energy (3 * k + 2) respE₁ + energy (3 * k + 2) respE₂ := by
    linarith [energy_resp k, energy_nonneg (3 * k + 2) respE₂]
  have hk1 : C ^ 2 < energy (3 * k + 2) respE₁ + energy (3 * k + 2) respE₂ := by
    have : (k : ℝ) ≤ (k : ℝ) * 8103 ^ 2 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    linarith
  rcases lt_or_ge C 0 with hC | hC
  · have := Real.sqrt_nonneg (energy (3 * k + 2) respE₁ + energy (3 * k + 2) respE₂)
    linarith
  · have := (Real.lt_sqrt hC).2 hk1
    linarith

end KalmanPeriodThree
