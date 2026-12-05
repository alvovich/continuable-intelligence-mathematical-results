import APQuadratic.Geometry

/-!
# The rate

The parameters `s_k` of the sequence satisfy `κ ≤ s_{k+1}^{-e} - s_k^{-e} ≤ K`,
`e = 2 (c + 2) ^ N - 2`.
-/

set_option autoImplicit false

namespace APQuadratic

open Finset

/-- The smallness condition on the first parameter. -/
theorem exists_start (c N : ℕ) : ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ corr c N * σ ^ 2 ≤ 1 := by
  have hc : 1 ≤ corr c N := by
    rw [corr]
    have h0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have h1 := one_le_base_pow c N
    have h2 : (1 : ℝ) ≤ 2 ^ (c + 2) ^ N := one_le_pow₀ one_le_two
    have h3 := one_le_mul_of_one_le_of_one_le h1 h2
    have h4 : 1 ≤ ((c : ℝ) + 2) * ((c : ℝ) + 2) ^ N :=
      one_le_mul_of_one_le_of_one_le (by linarith) h1
    exact one_le_mul_of_one_le_of_one_le h3 h4
  set D := corr c N with hD
  have hD0 : 0 < D := by linarith
  refine ⟨1 / D, by positivity, by rw [div_le_one hD0]; exact hc, ?_⟩
  have : D * (1 / D) ^ 2 = 1 / D := by field_simp
  rw [this, div_le_one hD0]
  exact hc

/-- The parameters of a sequence of alternating projections. -/
theorem exists_parameters (c N : ℕ) :
    ∃ s : ℕ → ℝ, ∃ x : ℕ → ℝ, ∀ k, 0 < s k ∧ s k ≤ 1 ∧ corr c N * s k ^ 2 ≤ 1 ∧
      s (k + 1) ≤ s k ∧ 0 ≤ x k ∧ s k = s (k + 1) * (1 + (c + 2) * x k) ∧
      mu c N (s k) (s (k + 1)) (N - 1) * s (k + 1) ^ c = x k := by
  obtain ⟨σ₀, h1, h2, h3⟩ := exists_start c N
  have hstep : ∀ σ : {σ : ℝ // 0 < σ ∧ σ ≤ 1 ∧ corr c N * σ ^ 2 ≤ 1},
      ∃ τ : {σ : ℝ // 0 < σ ∧ σ ≤ 1 ∧ corr c N * σ ^ 2 ≤ 1}, ∃ x : ℝ,
        τ.1 ≤ σ.1 ∧ 0 ≤ x ∧ σ.1 = τ.1 * (1 + (c + 2) * x) ∧
        mu c N σ.1 τ.1 (N - 1) * τ.1 ^ c = x := by
    rintro ⟨σ, hσ, hσ1, hσs⟩
    obtain ⟨s, x, hs, hsσ, hx, hσx, hmu⟩ := exists_step c N hσ hσ1
    refine ⟨⟨s, hs, hsσ.trans hσ1, ?_⟩, x, hsσ, hx, hσx, hmu⟩
    refine le_trans ?_ hσs
    have hc : 0 ≤ corr c N := by rw [corr]; positivity
    gcongr
  choose f g hf using hstep
  set S : ℕ → {σ : ℝ // 0 < σ ∧ σ ≤ 1 ∧ corr c N * σ ^ 2 ≤ 1} := fun k =>
    Nat.rec ⟨σ₀, h1, h2, h3⟩ (fun _ σ => f σ) k with hS
  refine ⟨fun k => (S k).1, fun k => g (S k), fun k => ?_⟩
  have h := hf (S k)
  exact ⟨(S k).2.1, (S k).2.2.1, (S k).2.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Bernoulli from below. -/
theorem one_add_mul_le_pow' {u : ℝ} (h : 0 ≤ u) (e : ℕ) : 1 + e * u ≤ (1 + u) ^ e :=
  one_add_mul_le_pow (by linarith) e

/-- One step of the rate. -/
theorem rate_step {σ s x c K : ℝ} {e : ℕ} (he : 1 ≤ e) (hs : 0 < s) (hsσ : s ≤ σ)
    (hσ : σ = s * (1 + 2 * x)) (hlow : s ^ e ≤ x) (hup : x ≤ K * s ^ e) (hx1 : 2 * x ≤ 1)
    (hc : c = 2 * e / 2 ^ e) :
    σ⁻¹ ^ e + c ≤ s⁻¹ ^ e ∧ s⁻¹ ^ e ≤ σ⁻¹ ^ e + e * 2 ^ e * (2 * K) := by
  have hσ0 : 0 < σ := hs.trans_le hsσ
  have hx0 : 0 ≤ x := (pow_pos hs e).le.trans hlow
  have hse : 0 < s ^ e := pow_pos hs e
  have hσe : 0 < σ ^ e := pow_pos hσ0 e
  have hmul : σ ^ e = s ^ e * (1 + 2 * x) ^ e := by rw [hσ, mul_pow]
  have e1 : s⁻¹ ^ e = σ⁻¹ ^ e * (1 + 2 * x) ^ e := by
    rw [inv_pow, inv_pow, hmul]
    have : (1 + 2 * x) ^ e ≠ 0 := by positivity
    field_simp
  have hinv : 0 < σ⁻¹ ^ e := by positivity
  constructor
  · have h1 := one_add_mul_le_pow' (u := 2 * x) (by linarith) e
    have h2 : c ≤ σ⁻¹ ^ e * (e * (2 * x)) := by
      have h3 : σ ^ e ≤ s ^ e * 2 ^ e := by
        rw [hmul]
        gcongr
        linarith
      have h4 : σ⁻¹ ^ e * s ^ e ≥ 1 / 2 ^ e := by
        rw [inv_pow, ge_iff_le, div_le_iff₀ (by positivity)]
        calc (1 : ℝ) = (σ ^ e)⁻¹ * σ ^ e := by rw [inv_mul_cancel₀ hσe.ne']
          _ ≤ (σ ^ e)⁻¹ * (s ^ e * 2 ^ e) := by gcongr
          _ = (σ ^ e)⁻¹ * s ^ e * 2 ^ e := by ring
      have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
      calc c = 2 * e * (1 / 2 ^ e) := by rw [hc]; ring
        _ ≤ 2 * e * (σ⁻¹ ^ e * s ^ e) := by gcongr
        _ = σ⁻¹ ^ e * (e * (2 * s ^ e)) := by ring
        _ ≤ σ⁻¹ ^ e * (e * (2 * x)) := by gcongr
    calc σ⁻¹ ^ e + c ≤ σ⁻¹ ^ e + σ⁻¹ ^ e * (e * (2 * x)) := by linarith
      _ = σ⁻¹ ^ e * (1 + e * (2 * x)) := by ring
      _ ≤ σ⁻¹ ^ e * (1 + 2 * x) ^ e := by gcongr
      _ = s⁻¹ ^ e := e1.symm
  · have h1 := one_add_pow_le (u := 2 * x) (by linarith) hx1 e
    have h2 : σ⁻¹ ^ e * x ≤ K := by
      have hK : 0 ≤ K := by
        have : 0 ≤ K * s ^ e := hx0.trans hup
        exact nonneg_of_mul_nonneg_left this hse
      calc σ⁻¹ ^ e * x ≤ σ⁻¹ ^ e * (K * s ^ e) := by gcongr
        _ ≤ σ⁻¹ ^ e * (K * σ ^ e) := by gcongr
        _ = K := by rw [inv_pow]; field_simp
    calc s⁻¹ ^ e = σ⁻¹ ^ e * (1 + 2 * x) ^ e := e1
      _ ≤ σ⁻¹ ^ e * (1 + e * 2 ^ e * (2 * x)) := by gcongr
      _ = σ⁻¹ ^ e + e * 2 ^ e * (2 * (σ⁻¹ ^ e * x)) := by ring
      _ ≤ σ⁻¹ ^ e + e * 2 ^ e * (2 * K) := by gcongr

/-- From two-sided linear growth of `s ^ (-e)` to the power law. -/
theorem power_law {s : ℕ → ℝ} {e : ℕ} (he : 1 ≤ e) (hs : ∀ k, 0 < s k) {c K : ℝ} (hc : 0 < c)
    (hcK : c ≤ K) (hlow : ∀ k, (s k)⁻¹ ^ e + c ≤ (s (k + 1))⁻¹ ^ e)
    (hup : ∀ k, (s (k + 1))⁻¹ ^ e ≤ (s k)⁻¹ ^ e + K) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ k : ℕ, 1 ≤ k →
      m * (k : ℝ) ^ (-(1 / (e : ℝ))) ≤ s k ∧ s k ≤ M * (k : ℝ) ^ (-(1 / (e : ℝ))) := by
  have he0 : (0 : ℝ) < e := by exact_mod_cast he
  have hlow' : ∀ k, c * k ≤ (s k)⁻¹ ^ e := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero, mul_zero]; have := hs 0; positivity
    | succ k ih => push_cast; have := hlow k; linarith
  have hup' : ∀ k, (s k)⁻¹ ^ e ≤ (s 0)⁻¹ ^ e + K * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => push_cast; have := hup k; linarith
  set P := (s 0)⁻¹ ^ e + K with hP
  have hK0 : 0 < K := hc.trans_le hcK
  have hP0 : 0 < P := by have := hs 0; positivity
  have hroot : ∀ k, s k = ((s k)⁻¹ ^ e) ^ (-(1 / (e : ℝ))) := by
    intro k
    have hk := hs k
    rw [inv_pow, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv, one_div,
      Real.pow_rpow_inv_natCast hk.le (by omega)]
  refine ⟨P ^ (-(1 / (e : ℝ))), c ^ (-(1 / (e : ℝ))), by positivity, by positivity,
    fun k hk => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 < (s k)⁻¹ ^ e := by have := hs k; positivity
  have hexp : -(1 / (e : ℝ)) ≤ 0 := by
    have : 0 < 1 / (e : ℝ) := by positivity
    linarith
  constructor
  · rw [← Real.mul_rpow hP0.le hk0.le]
    conv_rhs => rw [hroot k]
    refine Real.rpow_le_rpow_of_nonpos hpos ?_ hexp
    calc (s k)⁻¹ ^ e ≤ (s 0)⁻¹ ^ e + K * k := hup' k
      _ ≤ (s 0)⁻¹ ^ e * k + K * k := by
          gcongr
          refine le_mul_of_one_le_right ?_ hk1
          have := hs 0; positivity
      _ = P * k := by rw [hP]; ring
  · rw [← Real.mul_rpow hc.le hk0.le]
    conv_lhs => rw [hroot k]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (hlow' k) hexp

end APQuadratic
