import APQuadratic.Statement

/-!
# The scalar recursion

The degree is `c + 2`. For `N ≥ 1` and `0 < σ` the multipliers of one step are determined by the
next parameter `s`; the intermediate value theorem gives `s` with `σ = s (1 + (c + 2) x)`, where `x`
is `s ^ c` times the first multiplier, and `s ^ e ≤ x ≤ (c + 2) ^ (N - 1) s ^ e` with
`e = 2 (c + 2) ^ N - 2` for small `σ`.
-/

set_option autoImplicit false

namespace APQuadratic

/-- The multipliers from the last one downwards. -/
noncomputable def mu (c N : ℕ) (σ s : ℝ) : ℕ → ℝ
  | 0 => s ^ (c + 2) ^ N
  | m + 1 => s ^ (c + 2) ^ (N - 1 - m) *
      (1 + (c + 2) * (mu c N σ s m * s ^ ((c + 2) ^ (N - 1 - m) * c))) - σ ^ (c + 2) ^ (N - 1 - m)

theorem mu_succ_le {c N : ℕ} {σ s : ℝ} (hs : 0 ≤ s) (hsσ : s ≤ σ) (m : ℕ) :
    mu c N σ s (m + 1) ≤ (c + 2) * s ^ ((c + 2) ^ (N - 1 - m) * (c + 1)) * mu c N σ s m := by
  have h : s ^ (c + 2) ^ (N - 1 - m) ≤ σ ^ (c + 2) ^ (N - 1 - m) := by gcongr
  have e : s ^ ((c + 2) ^ (N - 1 - m) * (c + 1)) =
      s ^ (c + 2) ^ (N - 1 - m) * s ^ ((c + 2) ^ (N - 1 - m) * c) := by
    rw [← pow_add]; congr 1; ring
  rw [mu, e]
  linarith

/-- If one multiplier is nonnegative, so are all earlier ones. -/
theorem mu_nonneg_of {c N : ℕ} {σ s : ℝ} (hs : 0 < s) (hsσ : s ≤ σ) {m : ℕ}
    (h : 0 ≤ mu c N σ s m) : ∀ i ≤ m, 0 ≤ mu c N σ s i := by
  induction m with
  | zero =>
    intro i hi
    rw [Nat.le_zero.1 hi]; exact h
  | succ m ih =>
    have hm : 0 ≤ mu c N σ s m := by
      have h1 := mu_succ_le (c := c) (N := N) hs.le hsσ m
      have h2 := h.trans h1
      have h3 : 0 < ((c : ℝ) + 2) * s ^ ((c + 2) ^ (N - 1 - m) * (c + 1)) := by positivity
      exact nonneg_of_mul_nonneg_right h2 h3
    intro i hi
    rcases Nat.lt_or_ge i (m + 1) with h1 | h1
    · exact ih hm i (by omega)
    · rw [le_antisymm hi h1]; exact h

/-- The exponent of `s` that has accumulated after `m` steps. -/
def expo (c N : ℕ) : ℕ → ℕ
  | 0 => (c + 2) ^ N
  | m + 1 => expo c N m + (c + 2) ^ (N - 1 - m) * (c + 1)

theorem expo_add (c N m : ℕ) (hm : m ≤ N) :
    expo c N m + (c + 2) ^ (N - m) = 2 * (c + 2) ^ N := by
  induction m with
  | zero => rw [expo, Nat.sub_zero]; ring
  | succ m ih =>
    have h1 := ih (by omega)
    have e1 : N - m = (N - 1 - m) + 1 := by omega
    have e2 : N - (m + 1) = N - 1 - m := by omega
    rw [e1, pow_succ] at h1
    rw [expo, e2, ← h1]
    ring

theorem mu_le {c N : ℕ} {σ s : ℝ} (hs : 0 < s) (hsσ : s ≤ σ) {m : ℕ} (h : 0 ≤ mu c N σ s m) :
    mu c N σ s m ≤ ((c : ℝ) + 2) ^ m * s ^ expo c N m := by
  induction m with
  | zero => simp [mu, expo]
  | succ m ih =>
    have hm := mu_nonneg_of hs hsσ h m (Nat.le_succ m)
    calc mu c N σ s (m + 1)
        ≤ (c + 2) * s ^ ((c + 2) ^ (N - 1 - m) * (c + 1)) * mu c N σ s m := mu_succ_le hs.le hsσ m
      _ ≤ (c + 2) * s ^ ((c + 2) ^ (N - 1 - m) * (c + 1)) *
            (((c : ℝ) + 2) ^ m * s ^ expo c N m) := by
          gcongr
          exact ih hm
      _ = ((c : ℝ) + 2) ^ (m + 1) * s ^ expo c N (m + 1) := by rw [expo, pow_add]; ring

/-- A later multiplier against an earlier one. -/
theorem mu_later_le {c N : ℕ} {σ s : ℝ} (hs : 0 < s) (hsσ : s ≤ σ) {m : ℕ} (j : ℕ)
    (h : 0 ≤ mu c N σ s (m + j)) :
    mu c N σ s (m + j) * s ^ expo c N m ≤
      ((c : ℝ) + 2) ^ j * s ^ expo c N (m + j) * mu c N σ s m := by
  induction j with
  | zero => rw [Nat.add_zero, pow_zero, one_mul, mul_comm]
  | succ j ih =>
    have hj := mu_nonneg_of hs hsσ h (m + j) (Nat.le_succ _)
    have h1 := mu_succ_le (c := c) (N := N) hs.le hsσ (m + j)
    have h2 := ih hj
    have hpos : 0 ≤ ((c : ℝ) + 2) * s ^ ((c + 2) ^ (N - 1 - (m + j)) * (c + 1)) := by positivity
    calc mu c N σ s (m + (j + 1)) * s ^ expo c N m
        ≤ (c + 2) * s ^ ((c + 2) ^ (N - 1 - (m + j)) * (c + 1)) * mu c N σ s (m + j) *
            s ^ expo c N m := by gcongr; exact h1
      _ = (c + 2) * s ^ ((c + 2) ^ (N - 1 - (m + j)) * (c + 1)) *
            (mu c N σ s (m + j) * s ^ expo c N m) := by ring
      _ ≤ (c + 2) * s ^ ((c + 2) ^ (N - 1 - (m + j)) * (c + 1)) *
            (((c : ℝ) + 2) ^ j * s ^ expo c N (m + j) * mu c N σ s m) := by gcongr
      _ = ((c : ℝ) + 2) ^ (j + 1) * s ^ expo c N (m + (j + 1)) * mu c N σ s m := by
          rw [← Nat.add_assoc, expo, pow_add]; ring

/-- `(1 + u) ^ e ≤ 1 + e 2 ^ e u` for `0 ≤ u ≤ 1`. -/
theorem one_add_pow_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (e : ℕ) :
    (1 + u) ^ e ≤ 1 + e * 2 ^ e * u := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h2 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ one_le_two
    have h3 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    calc (1 + u) ^ (e + 1) = (1 + u) ^ e * (1 + u) := pow_succ _ _
      _ ≤ (1 + e * 2 ^ e * u) * (1 + u) := by gcongr
      _ = 1 + u + e * 2 ^ e * u * (1 + u) := by ring
      _ ≤ 1 + u + e * 2 ^ e * u * 2 := by gcongr; linarith
      _ ≤ 1 + (2 ^ e * 2) * u + e * 2 ^ e * u * 2 := by
          gcongr
          nlinarith
      _ = 1 + ((e + 1 : ℕ) : ℝ) * 2 ^ (e + 1) * u := by push_cast; ring

/-- One step: the next parameter and the first multiplier. -/
theorem exists_step (c N : ℕ) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    ∃ s x : ℝ, 0 < s ∧ s ≤ σ ∧ 0 ≤ x ∧ σ = s * (1 + (c + 2) * x) ∧
      mu c N σ s (N - 1) * s ^ c = x := by
  set f : ℝ → ℝ := fun x =>
    mu c N σ (σ / (1 + (c + 2) * x)) (N - 1) * (σ / (1 + (c + 2) * x)) ^ c - x with hf
  set X : ℝ := ((c : ℝ) + 2) ^ (N - 1) with hX
  have hX0 : (0 : ℝ) ≤ X := by positivity
  have hcont : ContinuousOn f (Set.Icc 0 X) := by
    have hs : ContinuousOn (fun x : ℝ => σ / (1 + (c + 2) * x)) (Set.Icc 0 X) := by
      refine continuousOn_const.div (by fun_prop) fun x hx => ?_
      have := hx.1
      positivity
    have hmu : ∀ m, ContinuousOn (fun x : ℝ => mu c N σ (σ / (1 + (c + 2) * x)) m)
        (Set.Icc 0 X) := by
      intro m
      induction m with
      | zero => simp only [mu]; exact hs.pow _
      | succ m ih =>
        simp only [mu]
        exact ((hs.pow _).mul (continuousOn_const.add (continuousOn_const.mul
          (ih.mul (hs.pow _))))).sub continuousOn_const
    exact ((hmu _).mul (hs.pow _)).sub continuousOn_id
  have h0 : 0 ≤ f 0 := by
    have hpos : ∀ m, 0 < mu c N σ σ m := by
      intro m
      induction m with
      | zero => rw [mu]; positivity
      | succ m ih =>
        rw [mu]
        have h1 : 0 < σ ^ (c + 2) ^ (N - 1 - m) := by positivity
        have h2 : 0 < ((c : ℝ) + 2) * (mu c N σ σ m * σ ^ ((c + 2) ^ (N - 1 - m) * c)) := by
          positivity
        nlinarith [mul_pos h1 h2]
    have h1 := hpos (N - 1)
    simp only [hf, mul_zero, add_zero, div_one, sub_zero]
    positivity
  have h1 : f X ≤ 0 := by
    set s := σ / (1 + (c + 2) * X) with hs
    have hs0 : 0 < s := by positivity
    have hsσ : s ≤ σ := div_le_self hσ.le (by
      have : 0 ≤ ((c : ℝ) + 2) * X := by positivity
      linarith)
    have hs1 : s ≤ 1 := hsσ.trans hσ1
    have hsc : s ^ c ≤ 1 := pow_le_one₀ hs0.le hs1
    have hsc0 : 0 ≤ s ^ c := by positivity
    simp only [hf, ← hs]
    rcases le_or_gt 0 (mu c N σ s (N - 1)) with h | h
    · have h2 := mu_le hs0 hsσ h
      have h3 : s ^ expo c N (N - 1) ≤ 1 := pow_le_one₀ hs0.le hs1
      have h4 : mu c N σ s (N - 1) ≤ X * 1 := h2.trans (by gcongr)
      have h5 : mu c N σ s (N - 1) * s ^ c ≤ X * 1 * 1 := by gcongr
      linarith
    · have : mu c N σ s (N - 1) * s ^ c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le hsc0
      linarith
  obtain ⟨x, hx, hfx⟩ : ∃ x ∈ Set.Icc 0 X, f x = 0 := by
    have := intermediate_value_Icc' hX0 hcont
    exact this ⟨h1, h0⟩
  have hx0 : 0 ≤ x := hx.1
  have hcx : 0 ≤ ((c : ℝ) + 2) * x := by positivity
  have h12 : 0 < 1 + ((c : ℝ) + 2) * x := by positivity
  refine ⟨σ / (1 + (c + 2) * x), x, by positivity, div_le_self hσ.le (by linarith), hx0, ?_, ?_⟩
  · field_simp
  · simp only [hf] at hfx
    linarith

/-- The constant that controls the corrections. -/
def corr (c N : ℕ) : ℝ :=
  ((c : ℝ) + 2) ^ N * 2 ^ (c + 2) ^ N * (((c : ℝ) + 2) * ((c : ℝ) + 2) ^ N)

theorem one_le_base_pow (c N : ℕ) : (1 : ℝ) ≤ ((c : ℝ) + 2) ^ N := by
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  exact one_le_pow₀ (by linarith)

/-- For small `σ` the first multiplier is at least `s ^ e`. -/
theorem step_bounds (c N : ℕ) (hN : 1 ≤ N) {σ s x : ℝ} (hs : 0 < s) (hsσ : s ≤ σ) (hx : 0 ≤ x)
    (hσs : σ = s * (1 + (c + 2) * x)) (hmu : mu c N σ s (N - 1) * s ^ c = x) (hs1 : s ≤ 1)
    (hsmall : corr c N * s ^ 2 ≤ 1) :
    s ^ (2 * (c + 2) ^ N - 2) ≤ x ∧ x ≤ ((c : ℝ) + 2) ^ (N - 1) * s ^ (2 * (c + 2) ^ N - 2) ∧
      (c + 2) * x ≤ 1 := by
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hdN : 2 ≤ (c + 2) ^ N := by
    calc 2 ≤ c + 2 := by omega
      _ = (c + 2) ^ 1 := (pow_one _).symm
      _ ≤ (c + 2) ^ N := Nat.pow_le_pow_right (by omega) hN
  have hlastexp : expo c N (N - 1) + (c + 2) = 2 * (c + 2) ^ N := by
    have h := expo_add c N (N - 1) (by omega)
    have e : N - (N - 1) = 1 := by omega
    rwa [e, pow_one] at h
  have hexp : expo c N (N - 1) + c = 2 * (c + 2) ^ N - 2 := by omega
  have hsc : 0 < s ^ c := by positivity
  have hmu0 : 0 ≤ mu c N σ s (N - 1) := by
    have h1 : 0 ≤ mu c N σ s (N - 1) * s ^ c := by rw [hmu]; exact hx
    exact nonneg_of_mul_nonneg_left h1 hsc
  have hupper : x ≤ ((c : ℝ) + 2) ^ (N - 1) * s ^ (2 * (c + 2) ^ N - 2) := by
    have h := mu_le hs hsσ hmu0
    calc x = mu c N σ s (N - 1) * s ^ c := hmu.symm
      _ ≤ ((c : ℝ) + 2) ^ (N - 1) * s ^ expo c N (N - 1) * s ^ c := by gcongr
      _ = ((c : ℝ) + 2) ^ (N - 1) * s ^ (2 * (c + 2) ^ N - 2) := by rw [← hexp, pow_add]; ring
  have hall := mu_nonneg_of hs hsσ hmu0
  have hs2 : 0 ≤ s ^ 2 := by positivity
  have hD1 := one_le_base_pow c N
  have hT1 : (1 : ℝ) ≤ 2 ^ (c + 2) ^ N := one_le_pow₀ one_le_two
  have hx1 : (c + 2) * x ≤ 1 := by
    have h1 : s ^ (2 * (c + 2) ^ N - 2) ≤ s ^ 2 := pow_le_pow_of_le_one hs.le hs1 (by omega)
    have h2 : ((c : ℝ) + 2) ^ (N - 1) ≤ ((c : ℝ) + 2) ^ N :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have h3 : ((c : ℝ) + 2) * ((c : ℝ) + 2) ^ N ≤ corr c N := by
      rw [corr]
      refine le_mul_of_one_le_left (by positivity) ?_
      exact one_le_mul_of_one_le_of_one_le hD1 hT1
    calc (c + 2) * x ≤ (c + 2) * (((c : ℝ) + 2) ^ (N - 1) * s ^ (2 * (c + 2) ^ N - 2)) := by gcongr
      _ ≤ (c + 2) * (((c : ℝ) + 2) ^ N * s ^ 2) := by gcongr
      _ = ((c : ℝ) + 2) * ((c : ℝ) + 2) ^ N * s ^ 2 := by ring
      _ ≤ corr c N * s ^ 2 := by gcongr
      _ ≤ 1 := hsmall
  refine ⟨?_, hupper, hx1⟩
  -- the lower bound along the chain
  have hstep : ∀ m, m + 1 ≤ N - 1 →
      s ^ ((c + 2) ^ (N - 1 - m) * (c + 1)) * mu c N σ s m ≤ mu c N σ s (m + 1) := by
    intro m hm
    set e := (c + 2) ^ (N - 1 - m) with he
    have he2 : 2 ≤ e := by
      rw [he]
      calc 2 ≤ c + 2 := by omega
        _ = (c + 2) ^ 1 := (pow_one _).symm
        _ ≤ (c + 2) ^ (N - 1 - m) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmm := hall m (by omega)
    have heN : e ≤ (c + 2) ^ N := Nat.pow_le_pow_right (by omega) (by omega)
    set Y := mu c N σ s m * s ^ (e * c) with hY
    have hY0 : 0 ≤ Y := by positivity
    -- the last multiplier against `mu m`
    have hlast : x ≤ ((c : ℝ) + 2) ^ N * s ^ 2 * Y := by
      obtain ⟨j, hj⟩ : ∃ j, N - 1 = m + j := ⟨N - 1 - m, by omega⟩
      have h := mu_later_le (c := c) (N := N) hs hsσ (m := m) j (by rw [← hj]; exact hmu0)
      rw [← hj] at h
      have hexpm : expo c N m + (c + 2) * e = 2 * (c + 2) ^ N := by
        have h1 := expo_add c N m (by omega)
        have e1 : N - m = (N - 1 - m) + 1 := by omega
        rw [e1, pow_succ, ← he] at h1
        rw [← h1]; ring
      have hde : (c + 2) * e = e * c + 2 * e := by ring
      have hexps : expo c N m + (e * c + 2) ≤ expo c N (N - 1) + c := by omega
      have hpos : 0 < s ^ expo c N m := by positivity
      have hjN : ((c : ℝ) + 2) ^ j ≤ ((c : ℝ) + 2) ^ N :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have h1 : x * s ^ expo c N m ≤ ((c : ℝ) + 2) ^ N * s ^ 2 * Y * s ^ expo c N m := by
        calc x * s ^ expo c N m = mu c N σ s (N - 1) * s ^ expo c N m * s ^ c := by
              rw [← hmu]; ring
          _ ≤ ((c : ℝ) + 2) ^ j * s ^ expo c N (N - 1) * mu c N σ s m * s ^ c := by gcongr
          _ = ((c : ℝ) + 2) ^ j * s ^ (expo c N (N - 1) + c) * mu c N σ s m := by
              rw [pow_add]; ring
          _ ≤ ((c : ℝ) + 2) ^ N * s ^ (expo c N m + (e * c + 2)) * mu c N σ s m := by
              gcongr ?_ * ?_ * mu c N σ s m
              exact pow_le_pow_of_le_one hs.le hs1 hexps
          _ = ((c : ℝ) + 2) ^ N * s ^ 2 * Y * s ^ expo c N m := by
              rw [hY, pow_add, pow_add]; ring
      exact le_of_mul_le_mul_right h1 hpos
    have hpow : (1 + (c + 2) * x) ^ e ≤ 1 + e * 2 ^ e * ((c + 2) * x) :=
      one_add_pow_le (by positivity) hx1 e
    have hcoef : (e : ℝ) * 2 ^ e ≤ ((c : ℝ) + 2) ^ N * 2 ^ (c + 2) ^ N := by
      have h1 : (e : ℝ) ≤ ((c : ℝ) + 2) ^ N := by exact_mod_cast heN
      have h2 : (2 : ℝ) ^ e ≤ 2 ^ (c + 2) ^ N := pow_le_pow_right₀ one_le_two heN
      gcongr
    have hfinal : (e : ℝ) * 2 ^ e * ((c + 2) * x) ≤ Y := by
      calc (e : ℝ) * 2 ^ e * ((c + 2) * x)
          ≤ ((c : ℝ) + 2) ^ N * 2 ^ (c + 2) ^ N * ((c + 2) * (((c : ℝ) + 2) ^ N * s ^ 2 * Y)) := by
            gcongr
        _ = corr c N * s ^ 2 * Y := by rw [corr]; ring
        _ ≤ 1 * Y := by gcongr
        _ = Y := one_mul _
    have hse : 0 < s ^ e := by positivity
    have hsplit : s ^ (e * (c + 1)) * mu c N σ s m = s ^ e * Y := by
      rw [hY, mul_add, mul_one, pow_add]; ring
    rw [hsplit, mu, ← he, ← hY]
    have hσe : σ ^ e = s ^ e * (1 + (c + 2) * x) ^ e := by
      conv_lhs => rw [hσs]
      rw [mul_pow]
    rw [hσe]
    have h1 : s ^ e * (1 + (c + 2) * x) ^ e ≤ s ^ e * (1 + Y) := by
      gcongr
      linarith
    have h2 : 0 ≤ s ^ e * (c * Y) := by positivity
    linarith
  have hchain : ∀ m, m ≤ N - 1 → s ^ expo c N m ≤ mu c N σ s m := by
    intro m
    induction m with
    | zero => intro _; rw [expo, mu]
    | succ m ih =>
      intro hm
      calc s ^ expo c N (m + 1) = s ^ ((c + 2) ^ (N - 1 - m) * (c + 1)) * s ^ expo c N m := by
            rw [expo, pow_add]; ring
        _ ≤ s ^ ((c + 2) ^ (N - 1 - m) * (c + 1)) * mu c N σ s m := by gcongr; exact ih (by omega)
        _ ≤ mu c N σ s (m + 1) := hstep m hm
  have h := hchain (N - 1) le_rfl
  calc s ^ (2 * (c + 2) ^ N - 2) = s ^ expo c N (N - 1) * s ^ c := by rw [← hexp, pow_add]
    _ ≤ mu c N σ s (N - 1) * s ^ c := by gcongr
    _ = x := hmu

end APQuadratic
