import Ehrhard.Phi

/-!
# The Ehrhard inequality for intervals of the line
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Ehrhard

/-- One positive point and two negative points. -/
private lemma three_points_aux {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ} (h : Φ x₁ + Φ x₂ + Φ x₃ = 1)
    (hy : φ x₁ * y₁ + φ x₂ * y₂ + φ x₃ * y₃ = 0) (h3 : 0 < x₃) :
    x₁ * φ x₁ * y₁ ^ 2 + x₂ * φ x₂ * y₂ ^ 2 + x₃ * φ x₃ * y₃ ^ 2 ≤ 0 := by
  have hsum : Φ (-x₃) = Φ x₁ + Φ x₂ := by rw [Φ_neg]; linarith
  have h1 : x₁ < -x₃ := strictMono_Φ.lt_iff_lt.1 (by linarith [Φ_pos x₂])
  have h2 : x₂ < -x₃ := strictMono_Φ.lt_iff_lt.1 (by linarith [Φ_pos x₁])
  have hm1 := mills_antitone (a := x₃) (b := -x₁) h3 (by simp only [mem_Ioi]; linarith)
    (by linarith)
  have hm2 := mills_antitone (a := x₃) (b := -x₂) h3 (by simp only [mem_Ioi]; linarith)
    (by linarith)
  simp only [neg_neg, φ_neg] at hm1 hm2
  have p1 := φ_pos x₁
  have p2 := φ_pos x₂
  have p3 := φ_pos x₃
  have q1 := Φ_pos x₁
  have q2 := Φ_pos x₂
  have q3 := Φ_pos (-x₃)
  -- `c = φ x₃ / (x₃ Φ(-x₃))`
  set c := φ x₃ / (x₃ * Φ (-x₃)) with hc
  have e3 : φ x₃ = c * x₃ * Φ (-x₃) := by rw [hc]; field_simp
  have e1 : φ x₁ ≤ c * (-x₁) * Φ x₁ := by
    have := (div_le_iff₀ (mul_pos (by linarith) q1)).1 hm1
    linarith
  have e2 : φ x₂ ≤ c * (-x₂) * Φ x₂ := by
    have := (div_le_iff₀ (mul_pos (by linarith) q2)).1 hm2
    linarith
  have hcpos : 0 < c := by positivity
  -- Cauchy–Schwarz with weights `uᵢ = φ xᵢ / (-xᵢ)`
  set u₁ := φ x₁ / (-x₁) with hu1
  set u₂ := φ x₂ / (-x₂) with hu2
  have n1 : 0 < -x₁ := by linarith
  have n2 : 0 < -x₂ := by linarith
  have u1 : 0 < u₁ := div_pos p1 n1
  have u2 : 0 < u₂ := div_pos p2 n2
  have u1le : u₁ ≤ c * Φ x₁ := by rw [hu1, div_le_iff₀ n1]; linarith
  have u2le : u₂ ≤ c * Φ x₂ := by rw [hu2, div_le_iff₀ n2]; linarith
  have f1 : φ x₁ = u₁ * (-x₁) := by rw [hu1]; exact (div_mul_cancel₀ _ n1.ne').symm
  have f2 : φ x₂ = u₂ * (-x₂) := by rw [hu2]; exact (div_mul_cancel₀ _ n2.ne').symm
  have hw : u₁ + u₂ ≤ c * Φ (-x₃) := by rw [hsum]; linarith
  have cs : (φ x₁ * y₁ + φ x₂ * y₂) ^ 2 ≤
      (u₁ + u₂) * (-(x₁ * φ x₁ * y₁ ^ 2 + x₂ * φ x₂ * y₂ ^ 2)) := by
    rw [f1, f2]
    nlinarith [mul_nonneg (mul_pos u1 u2).le (sq_nonneg (-x₁ * y₁ - -x₂ * y₂))]
  have nn : 0 ≤ -(x₁ * φ x₁ * y₁ ^ 2 + x₂ * φ x₂ * y₂ ^ 2) := by
    rw [f1, f2]
    nlinarith [mul_nonneg u1.le (sq_nonneg (x₁ * y₁)), mul_nonneg u2.le (sq_nonneg (x₂ * y₂))]
  have e : φ x₁ * y₁ + φ x₂ * y₂ = -(φ x₃ * y₃) := by linarith
  rw [e] at cs
  have key : (φ x₃ * y₃) ^ 2 ≤
      (c * Φ (-x₃)) * (-(x₁ * φ x₁ * y₁ ^ 2 + x₂ * φ x₂ * y₂ ^ 2)) := by
    have := mul_le_mul_of_nonneg_right hw nn
    nlinarith
  have hcq : 0 < c * Φ (-x₃) := mul_pos hcpos q3
  have e4 : (φ x₃ * y₃) ^ 2 = (c * Φ (-x₃)) * (x₃ * φ x₃ * y₃ ^ 2) := by
    rw [e3]; ring
  rw [e4] at key
  have := le_of_mul_le_mul_left key hcq
  linarith

/-- Second-order form of the one-dimensional Ehrhard inequality. -/
lemma three_points {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ} (h : Φ x₁ + Φ x₂ + Φ x₃ = 1)
    (hy : φ x₁ * y₁ + φ x₂ * y₂ + φ x₃ * y₃ = 0) :
    x₁ * φ x₁ * y₁ ^ 2 + x₂ * φ x₂ * y₂ ^ 2 + x₃ * φ x₃ * y₃ ^ 2 ≤ 0 := by
  rcases lt_or_ge 0 x₃ with h3 | h3
  · exact three_points_aux h hy h3
  rcases lt_or_ge 0 x₂ with h2 | h2
  · have := three_points_aux (x₁ := x₁) (x₂ := x₃) (x₃ := x₂) (y₁ := y₁) (y₂ := y₃) (y₃ := y₂)
      (by linarith) (by linarith) h2
    linarith
  rcases lt_or_ge 0 x₁ with h1 | h1
  · have := three_points_aux (x₁ := x₃) (x₂ := x₂) (x₃ := x₁) (y₁ := y₃) (y₂ := y₂) (y₃ := y₁)
      (by linarith) (by linarith) h1
    linarith
  have a := mul_nonneg (φ_pos x₁).le (sq_nonneg y₁)
  have b := mul_nonneg (φ_pos x₂).le (sq_nonneg y₂)
  have c := mul_nonneg (φ_pos x₃).le (sq_nonneg y₃)
  nlinarith

/-- The Ehrhard inequality for compact intervals: `{(l, r, a) | Φ a ≤ Φ r - Φ l}` is convex. -/
theorem interval_ehrhard {l₀ r₀ a₀ l₁ r₁ a₁ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h0 : Φ a₀ ≤ Φ r₀ - Φ l₀) (h1 : Φ a₁ ≤ Φ r₁ - Φ l₁) :
    Φ ((1 - t) * a₀ + t * a₁) ≤
      Φ ((1 - t) * r₀ + t * r₁) - Φ ((1 - t) * l₀ + t * l₁) := by
  have k0 : l₀ < r₀ := strictMono_Φ.lt_iff_lt.1 (by linarith [Φ_pos a₀])
  have k1 : l₁ < r₁ := strictMono_Φ.lt_iff_lt.1 (by linarith [Φ_pos a₁])
  set l : ℝ → ℝ := fun s => (1 - s) * l₀ + s * l₁ with hl
  set r : ℝ → ℝ := fun s => (1 - s) * r₀ + s * r₁ with hr
  have hld : ∀ s, HasDerivAt l (l₁ - l₀) s := fun s => by
    have := (((hasDerivAt_id s).const_sub 1).mul_const l₀).add ((hasDerivAt_id s).mul_const l₁)
    convert! this using 1; ring
  have hrd : ∀ s, HasDerivAt r (r₁ - r₀) s := fun s => by
    have := (((hasDerivAt_id s).const_sub 1).mul_const r₀).add ((hasDerivAt_id s).mul_const r₁)
    convert! this using 1; ring
  have hlr : ∀ s ∈ Icc (0 : ℝ) 1, l s < r s := fun s hs => by
    simp only [hl, hr]
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h; linarith
    · nlinarith [hs.2, mul_pos h (sub_pos.2 k1), mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 k0).le]
  set D : ℝ → ℝ := fun s => Φ (r s) - Φ (l s) with hD
  have hDpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < D s := fun s hs =>
    sub_pos.2 (strictMono_Φ (hlr s hs))
  have hDlt : ∀ s, D s < 1 := fun s => by
    simp only [hD]; linarith [Φ_lt_one (r s), Φ_pos (l s)]
  set N : ℝ → ℝ := fun s => φ (r s) * (r₁ - r₀) - φ (l s) * (l₁ - l₀) with hN
  have hDd : ∀ s, HasDerivAt D (N s) s := fun s =>
    ((hasDerivAt_Φ (r s)).comp s (hrd s)).sub ((hasDerivAt_Φ (l s)).comp s (hld s))
  set N' : ℝ → ℝ := fun s => -r s * φ (r s) * (r₁ - r₀) ^ 2 + l s * φ (l s) * (l₁ - l₀) ^ 2 with hN'
  have hNd : ∀ s, HasDerivAt N (N' s) s := fun s => by
    have := (((hasDerivAt_φ (r s)).comp s (hrd s)).mul_const (r₁ - r₀)).sub
      (((hasDerivAt_φ (l s)).comp s (hld s)).mul_const (l₁ - l₀))
    convert! this using 1
    simp only [hN']; ring
  set S : ℝ → ℝ := fun s => Q (D s) with hS
  have hSd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt S ((φ (S s))⁻¹ * N s) s := fun s hs =>
    (hasDerivAt_Q (hDpos s hs) (hDlt s)).comp s (hDd s)
  have hSd2 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => (φ (S s))⁻¹ * N s)
      ((-(-S s * φ (S s) * ((φ (S s))⁻¹ * N s)) / φ (S s) ^ 2) * N s + (φ (S s))⁻¹ * N' s) s :=
    fun s hs =>
      ((((hasDerivAt_φ (S s)).comp s (hSd s hs)).inv (φ_pos _).ne')).mul (hNd s)
  have hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) S := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
      (fun s hs => (hSd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hSd s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => (hSd2 s (interior_subset hs)).hasDerivWithinAt) fun s hs => ?_
    have hs' := interior_subset hs
    have p := φ_pos (S s)
    have hΦS : Φ (S s) = D s := Φ_Q (hDpos s hs') (hDlt s)
    have tp := three_points (x₁ := l s) (x₂ := S s) (x₃ := -r s) (y₁ := l₁ - l₀)
      (y₂ := (φ (S s))⁻¹ * N s) (y₃ := -(r₁ - r₀))
      (by rw [hΦS, Φ_neg]; simp only [hD]; ring)
      (by rw [φ_neg, ← mul_assoc, mul_inv_cancel₀ p.ne']; simp only [hN]; ring)
    rw [φ_neg] at tp
    have e : (-(-S s * φ (S s) * ((φ (S s))⁻¹ * N s)) / φ (S s) ^ 2) * N s + (φ (S s))⁻¹ * N' s
        = (φ (S s))⁻¹ * (l s * φ (l s) * (l₁ - l₀) ^ 2 +
          S s * φ (S s) * ((φ (S s))⁻¹ * N s) ^ 2 + -r s * φ (r s) * (-(r₁ - r₀)) ^ 2) := by
      simp only [hN']; field_simp; ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 p).le tp
  have hc := hconc.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (sub_nonneg.2 ht1) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hc
  have i0 : a₀ ≤ S 0 := by
    rw [← strictMono_Φ.le_iff_le]
    change Φ a₀ ≤ Φ (Q (D 0))
    rw [Φ_Q (hDpos 0 (left_mem_Icc.2 zero_le_one)) (hDlt 0)]
    simpa [hD, hl, hr] using h0
  have i1 : a₁ ≤ S 1 := by
    rw [← strictMono_Φ.le_iff_le]
    change Φ a₁ ≤ Φ (Q (D 1))
    rw [Φ_Q (hDpos 1 (right_mem_Icc.2 zero_le_one)) (hDlt 1)]
    simpa [hD, hl, hr] using h1
  have : (1 - t) * a₀ + t * a₁ ≤ S t :=
    (add_le_add (mul_le_mul_of_nonneg_left i0 (sub_nonneg.2 ht1))
      (mul_le_mul_of_nonneg_left i1 ht0)).trans hc
  have := strictMono_Φ.monotone this
  have e : Φ (S t) = D t := Φ_Q (hDpos t ⟨ht0, ht1⟩) (hDlt t)
  rw [e] at this
  exact this

/-- The symmetric interval of half-width `2 + s` has measure at least `Φ s`. -/
private lemma wide {s : ℝ} (hs : 0 ≤ s) : Φ s ≤ Φ (2 + s) - Φ (-2 - s) := by
  have e : Φ (-2 - s) = 1 - Φ (2 + s) := by rw [← Φ_neg]; congr 1; ring
  have hd : ∀ y, HasDerivAt (fun y => 2 * Φ (2 + y) - Φ y) (2 * φ (2 + y) - φ y) y := fun y => by
    have h1 : HasDerivAt (fun y => Φ (2 + y)) (φ (2 + y)) y := by
      have := (hasDerivAt_Φ (2 + y)).comp y ((hasDerivAt_id y).const_add 2)
      rw [mul_one] at this; exact this
    exact (h1.const_mul 2).sub (hasDerivAt_Φ y)
  have ha : AntitoneOn (fun y => 2 * Φ (2 + y) - Φ y) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    have ht' : 0 < t := ht
    have e1 : φ t = φ (2 + t) * Real.exp (2 + 2 * t) := by
      unfold φ; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have e2 := Real.add_one_le_exp (2 + 2 * t)
    rw [e1]
    nlinarith [φ_pos (2 + t)]
  have hl : Tendsto (fun y => 2 * Φ (2 + y) - Φ y) atTop (𝓝 (2 * 1 - 1)) :=
    ((tendsto_Φ_atTop.comp (tendsto_atTop_add_const_left _ 2 tendsto_id)).const_mul 2).sub
      tendsto_Φ_atTop
  have : (2 * 1 - 1 : ℝ) ≤ 2 * Φ (2 + s) - Φ s := by
    refine le_of_tendsto hl ?_
    filter_upwards [eventually_ge_atTop s] with y hy
    exact ha hs (hs.trans hy) hy
  rw [e]; linarith

/-- Gaussian isoperimetry for intervals. -/
theorem interval_isoperimetry {l r x τ : ℝ} (hτ : 0 ≤ τ) (h : Φ x ≤ Φ r - Φ l) :
    Φ (x + τ) ≤ Φ (r + τ) - Φ (l - τ) := by
  have key : ∀ n : ℕ, Φ ((1 - ((n : ℝ) + 1)⁻¹) * x + τ) ≤
      Φ ((1 - ((n : ℝ) + 1)⁻¹) * r + (((n : ℝ) + 1)⁻¹ * 2 + τ)) -
        Φ ((1 - ((n : ℝ) + 1)⁻¹) * l + (((n : ℝ) + 1)⁻¹ * (-2) - τ)) := fun n => by
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have := interval_ehrhard (t := ((n : ℝ) + 1)⁻¹) (inv_pos.2 hp).le
      (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) h
      (wide (s := ((n : ℝ) + 1) * τ) (by positivity))
    convert! this using 2
    · field_simp
    · congr 1; field_simp
    · congr 1; field_simp
  have hi : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 : Tendsto (fun n : ℕ => (1 - ((n : ℝ) + 1)⁻¹) * x + τ) atTop (𝓝 ((1 - 0) * x + τ)) :=
    ((hi.const_sub 1).mul_const x).add_const τ
  have h2 : Tendsto (fun n : ℕ => (1 - ((n : ℝ) + 1)⁻¹) * r + (((n : ℝ) + 1)⁻¹ * 2 + τ)) atTop
      (𝓝 ((1 - 0) * r + (0 * 2 + τ))) :=
    ((hi.const_sub 1).mul_const r).add ((hi.mul_const 2).add_const τ)
  have h3 : Tendsto (fun n : ℕ => (1 - ((n : ℝ) + 1)⁻¹) * l + (((n : ℝ) + 1)⁻¹ * (-2) - τ)) atTop
      (𝓝 ((1 - 0) * l + (0 * (-2) - τ))) :=
    ((hi.const_sub 1).mul_const l).add ((hi.mul_const (-2)).sub_const τ)
  have := le_of_tendsto_of_tendsto' ((continuous_Φ.tendsto _).comp h1)
    (((continuous_Φ.tendsto _).comp h2).sub ((continuous_Φ.tendsto _).comp h3)) key
  convert! this using 2
  · ring
  · congr 1; ring
  · congr 1; ring

end Ehrhard
