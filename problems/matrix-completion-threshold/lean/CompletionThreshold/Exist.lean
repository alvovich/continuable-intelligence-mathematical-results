import CompletionThreshold.Reduce

set_option autoImplicit false

/-!
# Spurious points below the threshold
-/

namespace CompletionThreshold

/-- A root of the equation of the two values. -/
theorem exists_root {z θ : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 3)
    (hθ : θ ^ 2 * z ^ 2 * (7 - z) ≤ (1 - z) ^ 3) :
    ∃ A, 0 ≤ A ∧ 3 * A ≤ 1 - z ∧ (θ ^ 2 * z ^ 2 * (7 - z) < (1 - z) ^ 3 → 3 * A < 1 - z) ∧
      (z ≤ 1 / 4 → 4 * A ≤ 1 - z) ∧ A * (2 + z) ^ 2 * (1 - z - A) ^ 2 =
        θ ^ 2 * z ^ 2 * (z + 1 + A) * (4 + (z - 3) * A + A ^ 2) := by
  have hcont : ∀ b, ContinuousOn (fun A : ℝ => A * (2 + z) ^ 2 * (1 - z - A) ^ 2 -
      θ ^ 2 * z ^ 2 * (z + 1 + A) * (4 + (z - 3) * A + A ^ 2)) (Set.Icc 0 b) := fun b => by
    fun_prop
  have h0 : (0 : ℝ) * (2 + z) ^ 2 * (1 - z - 0) ^ 2 -
      θ ^ 2 * z ^ 2 * (z + 1 + 0) * (4 + (z - 3) * 0 + 0 ^ 2) ≤ 0 := by
    have : 0 ≤ θ ^ 2 * z ^ 2 * (z + 1) := by positivity
    nlinarith
  have hc : 0 ≤ (1 - z) ^ 3 := pow_nonneg (by linarith) 3
  by_cases hz : z ≤ 1 / 4
  · -- the interval up to `(1 - z) / 4`
    have hA1 : 0 ≤ (1 - z) / 4 := by linarith
    have h1 : 0 ≤ (1 - z) / 4 * (2 + z) ^ 2 * (1 - z - (1 - z) / 4) ^ 2 -
        θ ^ 2 * z ^ 2 * (z + 1 + (1 - z) / 4) *
          (4 + (z - 3) * ((1 - z) / 4) + ((1 - z) / 4) ^ 2) := by
      have e1 : (1 - z) / 4 * (2 + z) ^ 2 * (1 - z - (1 - z) / 4) ^ 2 =
          9 / 64 * ((2 + z) ^ 2 * (1 - z) ^ 3) := by ring
      have e2 : 4 * (1 - z) ^ 3 ≤ (2 + z) ^ 2 * (1 - z) ^ 3 :=
        mul_le_mul_of_nonneg_right (by nlinarith) hc
      have e4 : (3 / 4 : ℝ) ^ 3 ≤ (1 - z) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have b1 : z ^ 2 ≤ 1 / 16 := by nlinarith
      have b0 : θ ^ 2 ≤ 1 / 9 := by nlinarith
      have b2 : z + 1 + (1 - z) / 4 ≤ 2 := by linarith
      have b3 : 4 + (z - 3) * ((1 - z) / 4) + ((1 - z) / 4) ^ 2 ≤ 4 := by nlinarith
      have b4 : 0 ≤ 4 + (z - 3) * ((1 - z) / 4) + ((1 - z) / 4) ^ 2 := by nlinarith
      have b5 : θ ^ 2 * z ^ 2 ≤ 1 / 9 * (1 / 16) :=
        mul_le_mul b0 b1 (sq_nonneg _) (by norm_num)
      have b6 : θ ^ 2 * z ^ 2 * (z + 1 + (1 - z) / 4) ≤ 1 / 9 * (1 / 16) * 2 :=
        mul_le_mul b5 b2 (by linarith) (by norm_num)
      have b7 : θ ^ 2 * z ^ 2 * (z + 1 + (1 - z) / 4) *
          (4 + (z - 3) * ((1 - z) / 4) + ((1 - z) / 4) ^ 2) ≤ 1 / 9 * (1 / 16) * 2 * 4 :=
        mul_le_mul b6 b3 b4 (by norm_num)
      rw [e1]
      norm_num at e4 b7
      linarith
    obtain ⟨A, ⟨hA0, hA⟩, h⟩ := intermediate_value_Icc hA1 (hcont _) (Set.mem_Icc.2 ⟨h0, h1⟩)
    exact ⟨A, hA0, by linarith, fun _ => by linarith, fun _ => by linarith, sub_eq_zero.1 h⟩
  · -- the interval up to `(1 - z) / 3`
    have hA1 : 0 ≤ (1 - z) / 3 := by linarith
    have e1 : (1 - z) / 3 * (2 + z) ^ 2 * (1 - z - (1 - z) / 3) ^ 2 -
        θ ^ 2 * z ^ 2 * (z + 1 + (1 - z) / 3) *
          (4 + (z - 3) * ((1 - z) / 3) + ((1 - z) / 3) ^ 2) =
        4 / 27 * (2 + z) ^ 2 * ((1 - z) ^ 3 - θ ^ 2 * z ^ 2 * (7 - z)) := by ring
    have h1 : 0 ≤ (1 - z) / 3 * (2 + z) ^ 2 * (1 - z - (1 - z) / 3) ^ 2 -
        θ ^ 2 * z ^ 2 * (z + 1 + (1 - z) / 3) *
          (4 + (z - 3) * ((1 - z) / 3) + ((1 - z) / 3) ^ 2) := by
      rw [e1]
      exact mul_nonneg (by positivity) (by linarith)
    obtain ⟨A, ⟨hA0, hA⟩, h⟩ := intermediate_value_Icc hA1 (hcont _) (Set.mem_Icc.2 ⟨h0, h1⟩)
    refine ⟨A, hA0, by linarith, fun hlt => ?_, fun h' => absurd h' hz, sub_eq_zero.1 h⟩
    refine lt_of_le_of_ne (by linarith) fun heq => ?_
    have hAe : A = (1 - z) / 3 := by linarith
    simp only [hAe] at h
    rw [e1] at h
    have : 0 < 4 / 27 * (2 + z) ^ 2 * ((1 - z) ^ 3 - θ ^ 2 * z ^ 2 * (7 - z)) :=
      mul_pos (by positivity) (by linarith)
    linarith

/-- The sum and the difference of the two values. -/
theorem exists_pair {z θ : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 3)
    (hθ : θ ^ 2 * z ^ 2 * (7 - z) ≤ (1 - z) ^ 3) : ∃ h d : ℝ, 0 ≤ h ∧ 0 < d ∧ 3 * h < d ∧
      (z + 1 + h ^ 2) * (d ^ 2 - h ^ 2) = 4 * (1 - h ^ 2) ∧
      2 * z * (h + θ * d) = h * (d ^ 2 - h ^ 2) ∧ 3 * h ^ 2 ≤ 1 - z ∧
      (θ ^ 2 * z ^ 2 * (7 - z) < (1 - z) ^ 3 → 3 * h ^ 2 < 1 - z) := by
  obtain ⟨A, hA0, hA, hAlt, hA4, hroot⟩ := exists_root hz0 hz1 hθ0 hθ1 hθ
  have hw : 0 < z + 1 + A := by linarith
  have hnum : 0 < 4 + (z - 3) * A + A ^ 2 := by nlinarith
  obtain ⟨B, hB⟩ : ∃ B, B = (4 + (z - 3) * A + A ^ 2) / (z + 1 + A) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  have hBw : B * (z + 1 + A) = 4 + (z - 3) * A + A ^ 2 := by
    rw [hB]
    field_simp
  have hN : (B - A - 2 * z) * (z + 1 + A) = 2 * (2 + z) * (1 - z - A) := by
    linear_combination hBw
  have hN0 : 0 ≤ B - A - 2 * z := by
    have : 0 ≤ (B - A - 2 * z) * (z + 1 + A) := by
      rw [hN]
      exact mul_nonneg (by linarith) (by linarith)
    exact nonneg_of_mul_nonneg_left this hw
  have hh : √A ^ 2 = A := Real.sq_sqrt hA0
  have hd : √B ^ 2 = B := Real.sq_sqrt hB0.le
  have h9 : 9 * A < B := by
    have h1 : 0 < (B - 9 * A) * (z + 1 + A) := by
      have h2 : (B - 9 * A) * (z + 1 + A) = 4 * ((1 - A) - 2 * A * (z + 1 + A)) := by
        linear_combination hBw
      rw [h2]
      by_cases hz : z ≤ 1 / 4
      · have h3 := hA4 hz
        have h4 : 2 * A * (z + 1 + A) ≤ (1 - z) / 2 * ((5 + 3 * z) / 4) :=
          mul_le_mul (by linarith) (by linarith) hw.le (by linarith)
        have h5 : (1 - z) / 2 * ((5 + 3 * z) / 4) < (3 + z) / 4 := by nlinarith
        linarith
      · have h4 : 2 * A * (z + 1 + A) ≤ 2 * ((1 - z) / 3) * (2 * (2 + z) / 3) :=
          mul_le_mul (by linarith) (by linarith) hw.le (by linarith)
        have h5 : 2 * ((1 - z) / 3) * (2 * (2 + z) / 3) < (2 + z) / 3 := by nlinarith
        linarith
    have := (mul_pos_iff_of_pos_right hw).1 h1
    linarith
  refine ⟨√A, √B, Real.sqrt_nonneg _, Real.sqrt_pos.2 hB0, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (3 * √A) ^ 2 < √B ^ 2 := by
      rw [mul_pow, hh, hd]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) h1
  · rw [hh, hd]
    linear_combination hBw
  · have key : 2 * z * θ * √B = √A * (B - A - 2 * z) := by
      have e1 : (2 * z * θ * √B) ^ 2 = (2 * z * θ) ^ 2 * B := by rw [mul_pow, hd]
      have e2 : (√A * (B - A - 2 * z)) ^ 2 = A * (B - A - 2 * z) ^ 2 := by rw [mul_pow, hh]
      rw [← sq_eq_sq₀ (by positivity) (mul_nonneg (Real.sqrt_nonneg _) hN0), e1, e2]
      have h1 : (z + 1 + A) ^ 2 * ((2 * z * θ) ^ 2 * B - A * (B - A - 2 * z) ^ 2) = 0 := by
        have h2 : (z + 1 + A) ^ 2 * ((2 * z * θ) ^ 2 * B - A * (B - A - 2 * z) ^ 2) =
            4 * z ^ 2 * θ ^ 2 * (z + 1 + A) * (B * (z + 1 + A)) -
              A * ((B - A - 2 * z) * (z + 1 + A)) ^ 2 := by ring
        rw [h2, hBw, hN]
        linear_combination -4 * hroot
      have h3 := (mul_eq_zero.1 h1).resolve_left (by positivity)
      linarith
    rw [hh, hd]
    linear_combination key
  · rw [hh]
    exact hA
  · rw [hh]
    exact hAlt

/-- A binary quadratic form with nonnegative determinant that is positive at one vector. -/
theorem binary_nonneg {p r s : ℝ} (hdet : s ^ 2 ≤ p * r) (ht : 0 < p + r - 2 * s) (X Y : ℝ) :
    0 ≤ p * X ^ 2 + 2 * s * X * Y + r * Y ^ 2 := by
  have h1 : (p + r - 2 * s) * (p * X ^ 2 + 2 * s * X * Y + r * Y ^ 2) =
      (p * X + s * Y - s * X - r * Y) ^ 2 + (p * r - s ^ 2) * (X + Y) ^ 2 := by ring
  have h2 : 0 ≤ (p + r - 2 * s) * (p * X ^ 2 + 2 * s * X * Y + r * Y ^ 2) := by
    rw [h1]
    have : 0 ≤ (p * r - s ^ 2) * (X + Y) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    positivity
  exact nonneg_of_mul_nonneg_right h2 ht

/-- The strict version. -/
theorem binary_pos {p r s : ℝ} (hdet : s ^ 2 < p * r) (ht : 0 < p + r - 2 * s) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ X Y : ℝ, κ * (X ^ 2 + Y ^ 2) ≤ p * X ^ 2 + 2 * s * X * Y + r * Y ^ 2 := by
  have hpr : 0 < p * r := lt_of_le_of_lt (sq_nonneg s) hdet
  have hp : 0 < p := by
    have h1 := binary_nonneg hdet.le ht 1 0
    have h2 : p ≠ 0 := fun h => by rw [h, zero_mul] at hpr; exact lt_irrefl _ hpr
    exact lt_of_le_of_ne (by linarith) (Ne.symm h2)
  have hr : 0 < r := (mul_pos_iff_of_pos_left hp).1 hpr
  refine ⟨(p * r - s ^ 2) / (p + r), div_pos (by linarith) (by linarith), fun X Y => ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  have h1 : (p * X ^ 2 + 2 * s * X * Y + r * Y ^ 2) * (p + r) -
      (p * r - s ^ 2) * (X ^ 2 + Y ^ 2) = (p * X + s * Y) ^ 2 + (s * X + r * Y) ^ 2 := by ring
  have h2 : 0 ≤ (p * X + s * Y) ^ 2 + (s * X + r * Y) ^ 2 := by positivity
  linarith

/-- The determinant of the binary form. -/
theorem det_form {z θ h d m K ε : ℝ} (hE1 : (z + 1 + h ^ 2) * (d ^ 2 - h ^ 2) = 4 * (1 - h ^ 2))
    (hE2 : 2 * z * (h + θ * d) = h * (d ^ 2 - h ^ 2)) (hK : K ≠ 0) (hL : m - K ≠ 0)
    (hz : ε * m = (1 - ε) * z) (hKθ : K = (1 + θ) / 2 * m) :
    K * (m - K) * (z + 1 + h ^ 2) ^ 2 *
      (((1 - ε) * (d * (d + 3 * h) / 2) / K + 2 * ε * ((h + d) / 2) ^ 2 - ε) *
        ((1 - ε) * (d * (d - 3 * h) / 2) / (m - K) + 2 * ε * ((h - d) / 2) ^ 2 - ε) -
          (ε * (2 * ((h + d) / 2) * ((h - d) / 2) - 1)) ^ 2) =
      (1 - ε) ^ 2 * (2 * (z + 1) * (z + 2) * (1 - z - 3 * h ^ 2)) := by
  rw [← det_identity hE1 hE2]
  have eK : ε * K = (1 - ε) * z * ((1 + θ) / 2) := by
    rw [hKθ]
    linear_combination (1 + θ) / 2 * hz
  have eL : ε * (m - K) = (1 - ε) * z * ((1 - θ) / 2) := by
    rw [hKθ]
    linear_combination (1 - θ) / 2 * hz
  obtain ⟨Da, hDa⟩ : ∃ Da, Da = (1 - ε) * (d * (d + 3 * h) / 2) := ⟨_, rfl⟩
  obtain ⟨Dc, hDc⟩ : ∃ Dc, Dc = (1 - ε) * (d * (d - 3 * h) / 2) := ⟨_, rfl⟩
  obtain ⟨L, hLd⟩ : ∃ L, L = m - K := ⟨_, rfl⟩
  rw [← hDa, ← hDc, ← hLd]
  rw [← hLd] at eL hL
  have h4 : ∀ a c : ℝ, K * L * ((Da / K + 2 * ε * a ^ 2 - ε) * (Dc / L + 2 * ε * c ^ 2 - ε) -
      (ε * (2 * a * c - 1)) ^ 2) = (Da + ε * K * (2 * a ^ 2 - 1)) *
        (Dc + ε * L * (2 * c ^ 2 - 1)) - ε * K * (ε * L) * (2 * a * c - 1) ^ 2 := by
    intro a c
    field_simp
    ring
  have h5 : ∀ X : ℝ, K * L * (z + 1 + h ^ 2) ^ 2 * X = (z + 1 + h ^ 2) ^ 2 * (K * L * X) :=
    fun X => by ring
  rw [h5, h4, eK, eL, hDa, hDc]
  ring

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {ε : ℝ}

/-- Every vertex outside a maximum independent set has a neighbour in it. -/
theorem exists_adj (hS : G.IsMaximumIndepSet S) {j : Fin n} (hj : j ∉ S) :
    ∃ i ∈ S, G.Adj j i := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : G.IsIndepSet ((insert j S : Finset (Fin n)) : Set (Fin n)) := by
    rw [Finset.coe_insert]
    intro x hx y hy hxy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hcon y hy
    · exact fun h => hcon x hx h.symm
    · exact hS.isIndepSet hx hy hxy
  have h2 := hS.maximum _ h1
  rw [Finset.card_insert_of_notMem hj] at h2
  omega

/-- The quadratic form on `S` for a point with two values. -/
theorem form_ge {ι : Type*} {S T : Finset ι} (hT : T ⊆ S) (hT0 : T.Nonempty)
    (hT1 : T.card < S.card) {x : ι → ℝ} {a c Da Dc κ : ℝ} (hxa : ∀ i ∈ T, x i = a)
    (hxc : ∀ i ∈ S, i ∉ T → x i = c) {D : ι → ℝ} (hDa : ∀ i ∈ T, D i = Da)
    (hDc : ∀ i ∈ S, i ∉ T → D i = Dc) (hκ0 : 0 ≤ κ) (hκa : κ ≤ Da) (hκc : κ ≤ Dc) {ε : ℝ}
    (hform : ∀ X Y : ℝ, κ * (X ^ 2 + Y ^ 2) ≤
      (Da / T.card + 2 * ε * a ^ 2 - ε) * X ^ 2 + 2 * (ε * (2 * a * c - 1)) * X * Y +
        (Dc / ((S.card : ℝ) - T.card) + 2 * ε * c ^ 2 - ε) * Y ^ 2) (v : ι → ℝ) :
    κ * ∑ i ∈ S, v i ^ 2 ≤ ∑ i ∈ S, D i * v i ^ 2 + 2 * ε * (∑ i ∈ S, x i * v i) ^ 2 -
      ε * (∑ i ∈ S, v i) ^ 2 := by
  classical
  have hK : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.2 hT0
  have hL : (0 : ℝ) < (S.card : ℝ) - T.card := by
    have : (T.card : ℝ) < S.card := by exact_mod_cast hT1
    linarith
  have hL1 : (1 : ℝ) ≤ (S.card : ℝ) - T.card := by
    have : (T.card : ℝ) + 1 ≤ S.card := by exact_mod_cast hT1
    linarith
  have hK1 : (1 : ℝ) ≤ T.card := by exact_mod_cast Finset.card_pos.2 hT0
  have hcs : ((S \ T).card : ℝ) = (S.card : ℝ) - T.card := by
    rw [Finset.card_sdiff_of_subset hT, Nat.cast_sub (Finset.card_le_card hT)]
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i ∈ T, v i := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ i ∈ S \ T, v i := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = ∑ i ∈ T, v i ^ 2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ i ∈ S \ T, v i ^ 2 := ⟨_, rfl⟩
  have hXU : X ^ 2 ≤ T.card * U := by
    rw [hX, hU]
    exact sq_sum_le_card_mul_sum_sq
  have hYW : Y ^ 2 ≤ ((S.card : ℝ) - T.card) * W := by
    rw [hY, hW, ← hcs]
    exact sq_sum_le_card_mul_sum_sq
  have e1 : ∑ i ∈ S, v i ^ 2 = W + U := by rw [hW, hU, Finset.sum_sdiff hT]
  have e2 : ∑ i ∈ S, v i = Y + X := by rw [hY, hX, Finset.sum_sdiff hT]
  have e3 : ∑ i ∈ S, x i * v i = c * Y + a * X := by
    rw [← Finset.sum_sdiff hT, hY, hX, Finset.mul_sum, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => by
      rw [hxc i (Finset.mem_sdiff.1 hi).1 (Finset.mem_sdiff.1 hi).2])
      (Finset.sum_congr rfl fun i hi => by rw [hxa i hi])
  have e4 : ∑ i ∈ S, D i * v i ^ 2 = Dc * W + Da * U := by
    rw [← Finset.sum_sdiff hT, hW, hU, Finset.mul_sum, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => by
      rw [hDc i (Finset.mem_sdiff.1 hi).1 (Finset.mem_sdiff.1 hi).2])
      (Finset.sum_congr rfl fun i hi => by rw [hDa i hi])
  rw [e1, e2, e3, e4]
  have hXU' : X ^ 2 / T.card ≤ U := by
    rw [div_le_iff₀ hK]
    linarith
  have hYW' : Y ^ 2 / ((S.card : ℝ) - T.card) ≤ W := by
    rw [div_le_iff₀ hL]
    linarith
  have h1 := mul_le_mul_of_nonneg_left hXU' (sub_nonneg.2 hκa)
  have h2 := mul_le_mul_of_nonneg_left hYW' (sub_nonneg.2 hκc)
  have h3 := hform X Y
  have h4 : κ * (X ^ 2 / T.card) ≤ κ * X ^ 2 :=
    mul_le_mul_of_nonneg_left (div_le_self (sq_nonneg _) hK1) hκ0
  have h5 : κ * (Y ^ 2 / ((S.card : ℝ) - T.card)) ≤ κ * Y ^ 2 :=
    mul_le_mul_of_nonneg_left (div_le_self (sq_nonneg _) hL1) hκ0
  have h6 : Da / T.card * X ^ 2 = Da * (X ^ 2 / T.card) := by ring
  have h7 : Dc / ((S.card : ℝ) - T.card) * Y ^ 2 = Dc * (Y ^ 2 / ((S.card : ℝ) - T.card)) := by
    ring
  nlinarith

/-- A spurious second-order critical point with two values on `S`; it is a local minimum if the
condition is strict. -/
theorem exists_point (hn : 0 < n) (hS : G.IsMaximumIndepSet S) (h0 : 0 ≤ ε) (hε1 : ε < 1)
    {T : Finset (Fin n)} (hT : T ⊆ S) (hT0 : T.Nonempty) (hT1 : T.card < S.card) {z θ : ℝ}
    (hz : ε * S.card = (1 - ε) * z) (hTθ : (T.card : ℝ) = (1 + θ) / 2 * S.card) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / 3) (hz1 : z ≤ 1) (hθ : θ ^ 2 * z ^ 2 * (7 - z) ≤ (1 - z) ^ 3) :
    ∃ u, SecondOrderCritical (objective G S ε) u ∧ Spurious S u ∧
      (θ ^ 2 * z ^ 2 * (7 - z) < (1 - z) ^ 3 → IsLocalMin (objective G S ε) u) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = S.card := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hT1
  have hq : 0 < 1 - ε := by linarith
  have hz0 : 0 ≤ z := by
    have h1 : 0 ≤ (1 - ε) * z := by
      rw [← hz, ← hm]
      exact mul_nonneg h0 hm0.le
    exact nonneg_of_mul_nonneg_right h1 hq
  obtain ⟨h, d, hh0, hd0, hd3, hE1, hE2, hfold, hfold'⟩ := exists_pair hz0 hz1 hθ0 hθ1 hθ
  obtain ⟨a, ha⟩ : ∃ a, a = (h + d) / 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (h - d) / 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; linarith
  have hc0 : c < 0 := by rw [hc]; linarith
  -- the point
  obtain ⟨x, hx⟩ : ∃ x : Fin n → ℝ, x = fun i => if i ∈ T then a else if i ∈ S then c else 0 :=
    ⟨_, rfl⟩
  have hxa : ∀ i ∈ T, x i = a := fun i hi => by rw [hx]; simp [hi]
  have hxc : ∀ i ∈ S, i ∉ T → x i = c := fun i hi hi' => by rw [hx]; simp [hi, hi']
  obtain ⟨u, hu⟩ : ∃ u : Fin n → ℝ, u = fun i => x i / S.card := ⟨_, rfl⟩
  have hux : ∀ i, u i = x i / S.card := fun i => by rw [hu]
  have hout : ∀ i ∉ S, u i = 0 := fun i hi => by
    have hi' : i ∉ T := fun h' => hi (hT h')
    rw [hux, hx]
    simp [hi, hi']
  have hmne : (S.card : ℝ) ≠ 0 := by rw [← hm]; exact hm0.ne'
  -- the sums
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ i ∈ S, x i ^ 2 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ i ∈ S, x i := ⟨_, rfl⟩
  have eP : ε * P = (1 - ε) * (1 - (a ^ 2 + a * c + c ^ 2)) := by
    have h1 : P = T.card * a ^ 2 + ((S.card : ℝ) - T.card) * c ^ 2 := by
      rw [hP]
      exact sum_two hT hxa hxc fun t => t ^ 2
    have h2 : ε * P = (1 - ε) * (z * ((1 + θ) / 2 * a ^ 2 + (1 - θ) / 2 * c ^ 2)) := by
      rw [h1, hTθ]
      linear_combination ((1 + θ) / 2 * a ^ 2 + (1 - θ) / 2 * c ^ 2) * hz
    rw [h2, ha, hc]
    linear_combination (1 - ε) / 4 * hE1 + (1 - ε) * h / 4 * hE2
  have es : ε * s = -((1 - ε) * (a * c * (a + c))) := by
    have h1 : s = T.card * a + ((S.card : ℝ) - T.card) * c := by
      rw [hs]
      exact sum_two hT hxa hxc fun t => t
    have h2 : ε * s = (1 - ε) * (z * ((1 + θ) / 2 * a + (1 - θ) / 2 * c)) := by
      rw [h1, hTθ]
      linear_combination ((1 + θ) / 2 * a + (1 - θ) / 2 * c) * hz
    rw [h2, ha, hc]
    linear_combination (1 - ε) / 4 * hE2
  have hval : ∀ i ∈ S, x i = a ∨ x i = c := fun i hi => by
    by_cases hi' : i ∈ T
    · exact Or.inl (hxa i hi')
    · exact Or.inr (hxc i hi hi')
  -- the gradient
  have hgrad : ∀ k, ∑ j, raw G S ε k j * ((u k * u j - truth S k * truth S j) * u j) = 0 := by
    intro k
    by_cases hk : k ∈ S
    · have h1 := grad_eq (ε := ε) hS.isIndepSet hmne hout hux hk
      rw [← hP, ← hs, eP, es] at h1
      have h2 : (1 - ε) * x k ^ 3 + ((1 - ε) * (1 - (a ^ 2 + a * c + c ^ 2)) - (1 - ε)) * x k -
          -((1 - ε) * (a * c * (a + c))) = 0 := by
        rcases hval k hk with h | h <;> rw [h] <;> ring
      rw [h2] at h1
      exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero 3 hmne)
    · refine Finset.sum_eq_zero fun j _ => ?_
      rw [hout k hk, truth, if_neg hk]
      ring
  have hfirst : ∀ v, first (raw G S ε) (truth S) u v = 0 := fun v => by
    rw [first_eq _ _ _ _ raw_comm]
    simp only [hgrad, mul_zero, Finset.sum_const_zero]
  -- the second derivative
  obtain ⟨Da, hDa⟩ : ∃ Da, Da = (1 - ε) * (d * (d + 3 * h) / 2) := ⟨_, rfl⟩
  obtain ⟨Dc, hDc⟩ : ∃ Dc, Dc = (1 - ε) * (d * (d - 3 * h) / 2) := ⟨_, rfl⟩
  have hd1 : 0 < d + 3 * h := by linarith
  have hd2 : 0 < d - 3 * h := by linarith
  have hDa0 : 0 < Da := by rw [hDa]; positivity
  have hDc0 : 0 < Dc := by rw [hDc]; positivity
  have hDaeq : ∀ i ∈ T, 3 * (1 - ε) * x i ^ 2 + (ε * P - (1 - ε)) = Da := fun i hi => by
    rw [eP, hxa i hi, hDa, ha, hc]
    ring
  have hDceq : ∀ i ∈ S, i ∉ T → 3 * (1 - ε) * x i ^ 2 + (ε * P - (1 - ε)) = Dc :=
    fun i hi hi' => by
      rw [eP, hxc i hi hi', hDc, ha, hc]
      ring
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = T.card := ⟨_, rfl⟩
  have hK : 0 < K := by
    rw [hKd]
    exact_mod_cast Finset.card_pos.2 hT0
  have hL : 0 < m - K := by
    have : (T.card : ℝ) < S.card := by exact_mod_cast hT1
    rw [hm, hKd]
    linarith
  have hKθ : K = (1 + θ) / 2 * m := by rw [hKd, hm, hTθ]
  obtain ⟨p, hp⟩ : ∃ p, p = Da / K + 2 * ε * a ^ 2 - ε := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Dc / (m - K) + 2 * ε * c ^ 2 - ε := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ε * (2 * a * c - 1) := ⟨_, rfl⟩
  have ht : 0 < p + r - 2 * b := by
    have h1 : p + r - 2 * b = Da / K + Dc / (m - K) + 2 * ε * (a - c) ^ 2 := by
      rw [hp, hr, hb]
      ring
    rw [h1]
    have : 0 ≤ 2 * ε * (a - c) ^ 2 := by positivity
    positivity
  have hdetX : K * (m - K) * (z + 1 + h ^ 2) ^ 2 * (p * r - b ^ 2) =
      (1 - ε) ^ 2 * (2 * (z + 1) * (z + 2) * (1 - z - 3 * h ^ 2)) := by
    rw [hp, hr, hb, hDa, hDc, ha, hc]
    exact det_form hE1 hE2 hK.ne' hL.ne' (by rw [hm]; exact hz) hKθ
  have hpos : 0 < K * (m - K) * (z + 1 + h ^ 2) ^ 2 := by positivity
  have hdet : b ^ 2 ≤ p * r := by
    have h1 : 0 ≤ K * (m - K) * (z + 1 + h ^ 2) ^ 2 * (p * r - b ^ 2) := by
      rw [hdetX]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
    have := nonneg_of_mul_nonneg_right h1 hpos
    linarith
  -- the second derivative at all directions
  have hsec : ∀ κ : ℝ, 0 ≤ κ → κ ≤ Da → κ ≤ Dc → (∀ X Y : ℝ, κ * (X ^ 2 + Y ^ 2) ≤
      p * X ^ 2 + 2 * b * X * Y + r * Y ^ 2) → ∀ v, 2 / (S.card : ℝ) ^ 2 * (κ * ∑ i ∈ S, v i ^ 2) +
        2 * ∑ j ∈ Sᶜ, v j ^ 2 * ∑ i ∈ S, raw G S ε j i * u i ^ 2 ≤
          second (raw G S ε) (truth S) u v := by
    intro κ hκ0 hκa hκc hform v
    rw [second_eq hS.isIndepSet hmne hout hux, ← hP]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
    refine form_ge hT hT0 hT1 hxa hxc hDaeq hDceq hκ0 hκa hκc ?_ v
    intro X Y
    have h1 := hform X Y
    rw [hp, hr, hb, hKd, hm] at h1
    exact h1
  have hrest : ∀ v : Fin n → ℝ, 0 ≤ ∑ j ∈ Sᶜ, v j ^ 2 * ∑ i ∈ S, raw G S ε j i * u i ^ 2 :=
    fun v => Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun i _ => mul_nonneg (raw_nonneg h0 j i) (sq_nonneg _))
  refine ⟨u, ?_, ?_, fun hlt => ?_⟩
  · rw [secondOrderCritical_iff hn h0]
    intro v
    refine ⟨hfirst v, ?_⟩
    have h1 := hsec 0 le_rfl hDa0.le hDc0.le (fun X Y => by
      rw [zero_mul]
      exact binary_nonneg hdet ht X Y) v
    have h2 := hrest v
    rw [zero_mul, mul_zero, zero_add] at h1
    linarith
  · obtain ⟨i, hi⟩ := hT0
    obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_notMem_of_card_lt_card hT1
    refine ⟨i, j, fun heq => ?_⟩
    rw [hux, hux, hxa i hi, hxc j hj hj', truth, truth, if_pos (hT hi), if_pos hj,
      div_mul_div_comm, div_mul_div_comm, div_left_inj' (mul_ne_zero hmne hmne)] at heq
    have := mul_neg_of_pos_of_neg ha0 hc0
    linarith
  · -- positive definiteness
    have hdet' : b ^ 2 < p * r := by
      have h1 : 0 < K * (m - K) * (z + 1 + h ^ 2) ^ 2 * (p * r - b ^ 2) := by
        rw [hdetX]
        have h2 := hfold' hlt
        exact mul_pos (by positivity) (mul_pos (by positivity) (by linarith))
      have := (mul_pos_iff_of_pos_left hpos).1 h1
      linarith
    obtain ⟨κ₀, hκ₀, hform⟩ := binary_pos hdet' ht
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = min κ₀ (min Da Dc) := ⟨_, rfl⟩
    have hκ0 : 0 < κ := by rw [hκ]; exact lt_min hκ₀ (lt_min hDa0 hDc0)
    have hκa : κ ≤ Da := by rw [hκ]; exact (min_le_right _ _).trans (min_le_left _ _)
    have hκc : κ ≤ Dc := by rw [hκ]; exact (min_le_right _ _).trans (min_le_right _ _)
    have hκκ : κ ≤ κ₀ := by rw [hκ]; exact min_le_left _ _
    obtain ⟨η, hη⟩ : ∃ η, η = min (a ^ 2) (c ^ 2) / (S.card : ℝ) ^ 2 := ⟨_, rfl⟩
    have hη0 : 0 < η := by
      rw [hη]
      have h1 : 0 < c ^ 2 := sq_pos_of_ne_zero hc0.ne
      have h2 : 0 < min (a ^ 2) (c ^ 2) := lt_min (pow_pos ha0 2) h1
      exact div_pos h2 (pow_pos (by rw [← hm]; exact hm0) 2)
    have hsecond : ∀ v, min (2 / (S.card : ℝ) ^ 2 * κ) (2 * η) * ∑ i, v i ^ 2 ≤
        second (raw G S ε) (truth S) u v := by
      intro v
      refine le_trans ?_ (hsec κ hκ0.le hκa hκc (fun X Y =>
        (mul_le_mul_of_nonneg_right hκκ (by positivity)).trans (hform X Y)) v)
      rw [← Finset.sum_add_sum_compl S, mul_add]
      refine add_le_add ?_ ?_
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _)
          (Finset.sum_nonneg fun i _ => sq_nonneg _)
      · have h1 : ∀ j ∈ Sᶜ, η * v j ^ 2 ≤ v j ^ 2 * ∑ i ∈ S, raw G S ε j i * u i ^ 2 := by
          intro j hj
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          obtain ⟨i, hi, hadj⟩ := exists_adj hS (Finset.mem_compl.1 hj)
          have h2 : raw G S ε j i * u i ^ 2 ≤ ∑ i ∈ S, raw G S ε j i * u i ^ 2 :=
            Finset.single_le_sum (f := fun i => raw G S ε j i * u i ^ 2)
              (fun k _ => mul_nonneg (raw_nonneg h0 j k) (sq_nonneg _)) hi
          refine le_trans ?_ h2
          rw [raw_adj hadj, one_mul, hux, div_pow, hη]
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          rcases hval i hi with h | h <;> rw [h]
          · exact min_le_left _ _
          · exact min_le_right _ _
        have h3 : 0 ≤ ∑ i ∈ Sᶜ, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        calc min (2 / (S.card : ℝ) ^ 2 * κ) (2 * η) * ∑ i ∈ Sᶜ, v i ^ 2
            ≤ 2 * η * ∑ i ∈ Sᶜ, v i ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) h3
          _ = 2 * ∑ i ∈ Sᶜ, η * v i ^ 2 := by rw [← Finset.mul_sum]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) two_pos.le
    have hSc : (0 : ℝ) < S.card := by rw [← hm]; exact hm0
    have h1 := isLocalMin_of_second (raw G S ε) (truth S) u (raw_nonneg h0) hfirst
      (lt_min (mul_pos (div_pos two_pos (pow_pos hSc 2)) hκ0) (mul_pos two_pos hη0)) hsecond
    have h2 := inv_pos.2 (normalization_pos (G := G) (S := S) hn h0)
    refine h1.mono fun y hy => ?_
    rw [objective_eq, objective_eq]
    exact mul_le_mul_of_nonneg_right hy h2.le

end CompletionThreshold
