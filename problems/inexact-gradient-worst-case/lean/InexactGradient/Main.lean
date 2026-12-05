import InexactGradient.Best

set_option autoImplicit false

/-!
# The main theorem
-/

namespace InexactGradient

open scoped RealInnerProductSpace Gradient

section Rates

variable {L δ hs ρs h : ℝ}

/-- The normalized form of the two criteria at one instance. -/
theorem criteria {n : ℕ} {f : Space n → ℝ} {x d : Space n} {ρ : ℝ} (hL : 0 < L)
    (H : IsInstance L δ f x d)
    (hb : ρ * ‖∇ f (next L h x d)‖ ^ 2 ≤ L * (f x - f (next L h x d))) :
    (ρ + 1 / 2) * ‖∇ f (next L h x d)‖ ^ 2 ≤ L * (f x - ⨅ y, f y) ∧
      (L * (f x - ⨅ y, f y) = (ρ + 1 / 2) * ‖∇ f (next L h x d)‖ ^ 2 →
        L * (f x - f (next L h x d)) = ρ * ‖∇ f (next L h x d)‖ ^ 2) := by
  have hg := mul_le_mul_of_nonneg_left (H.1.gap hL (next L h x d)) hL.le
  have e : L * (‖∇ f (next L h x d)‖ ^ 2 / (2 * L)) = 1 / 2 * ‖∇ f (next L h x d)‖ ^ 2 := by
    field_simp
  rw [e] at hg
  constructor
  · nlinarith
  · intro heq
    nlinarith

theorem isLeast_decrease (hL : 0 < L) (hδ : 0 ≤ δ) (hh : 0 < h) {ρ : ℝ} (hρ : 0 < ρ)
    (hA : Attains δ h ρ)
    (hU : ∀ (n : ℕ) (g₀ g₁ d : Space n) (Δ : ℝ), Step δ h g₀ g₁ d Δ → ρ * ‖g₁‖ ^ 2 ≤ Δ) :
    IsLeast {C | DecreaseBound L δ h C} (1 / ρ) := by
  constructor
  · intro n f x d H
    have := hU n _ _ _ _ (step_of_instance (h := h) hL H)
    rw [div_le_iff₀ hL, one_div, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hρ]
    linarith
  · intro C hC
    obtain ⟨f, x, d, H, hne, hdec, -⟩ := exists_instance hL hδ hh.ne' hA
    have h1 := hC 2 f x d H
    have hN : 0 < ‖∇ f (next L h x d)‖ ^ 2 := by positivity
    rw [div_le_iff₀ hL, mul_assoc, mul_comm _ L, hdec, ← mul_assoc] at h1
    rw [div_le_iff₀ hρ]
    exact le_of_mul_le_mul_right (by linarith) hN

theorem isLeast_gap (hL : 0 < L) (hδ : 0 ≤ δ) (hh : 0 < h) {ρ : ℝ} (hρ : 0 < ρ)
    (hA : Attains δ h ρ)
    (hU : ∀ (n : ℕ) (g₀ g₁ d : Space n) (Δ : ℝ), Step δ h g₀ g₁ d Δ → ρ * ‖g₁‖ ^ 2 ≤ Δ) :
    IsLeast {C | GapBound L δ h C} (1 / (ρ + 1 / 2)) := by
  have hρ' : 0 < ρ + 1 / 2 := by linarith
  constructor
  · intro n f x d H
    have := (criteria hL H (hU n _ _ _ _ (step_of_instance (h := h) hL H))).1
    rw [div_le_iff₀ hL, one_div, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hρ']
    linarith
  · intro C hC
    obtain ⟨f, x, d, H, hne, -, hgap⟩ := exists_instance hL hδ hh.ne' hA
    have h1 := hC 2 f x d H
    have hN : 0 < ‖∇ f (next L h x d)‖ ^ 2 := by positivity
    rw [div_le_iff₀ hL, mul_assoc, mul_comm _ L, hgap, ← mul_assoc] at h1
    rw [div_le_iff₀ hρ']
    exact le_of_mul_le_mul_right (by linarith) hN

/-- The quadratic instance of the extremal function, from the point `(1, 0)`. -/
theorem quadratic_instance (hL : 0 < L) (hδ : 0 ≤ δ) (h : ℝ) :
    IsInstance L δ (model L) (pt 1 0) (L • pt (1 + δ) 0) ∧
      next L h (pt 1 0) (L • pt (1 + δ) 0) = pt (1 - h * (1 + δ)) 0 ∧
      ‖∇ (model L) (pt (1 - h * (1 + δ)) 0)‖ ^ 2 / L = L * (1 - h * (1 + δ)) ^ 2 ∧
      model L (pt 1 0) = L / 2 ∧
      model L (pt (1 - h * (1 + δ)) 0) = L * (1 - h * (1 + δ)) ^ 2 / 2 := by
  have hn : ∀ a b : ℝ, ‖L • pt a b‖ ^ 2 = L ^ 2 * (a ^ 2 + b ^ 2) := fun a b => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_pt_sq]
  refine ⟨⟨smoothConvex_model hL, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [IsInexactGradient, gradient_model, ← smul_sub, norm_smul, norm_smul, pt_zero, pt_one,
      pt_sub, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg L)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, norm_pt_sq, norm_pt_sq]
    simp
  · rw [next, smul_smul, div_mul_cancel₀ _ hL.ne', smul_pt, pt_sub]
    simp
  · rw [gradient_model, hn]
    simp
    field_simp
  · simp [model, hub_of_le zero_le_one]
    ring
  · simp [model, hub_of_le zero_le_one]
    ring

theorem best_decrease (hL : 0 < L) (hδ : 0 < δ) (hδ1 : δ < 1) (hhs : 0 < hs)
    (hhs2 : hs < 2 / (1 + δ)) (hρs : 0 < ρs)
    (hR : ∀ h, 0 < h → h < 2 / (1 + δ) → RegimeAt δ hs ρs h) :
    IsBestStep (DecreaseBound L δ) hs := by
  have hδ' : 0 < 1 + δ := by linarith
  obtain ⟨ρ, α, β, ξ, hρ, -, hρe, hA, hU, -⟩ := hR hs hhs hhs2
  obtain rfl := hρe rfl
  refine ⟨1 / ρ, isLeast_decrease hL hδ.le hhs hρ hA fun n g₀ g₁ d Δ H => (hU n g₀ g₁ d Δ H).1,
    fun h hh0 hne C hC => ?_⟩
  obtain ⟨hI, hn, hg, hf0, hf1⟩ := quadratic_instance hL hδ.le h
  have hq := hC 2 _ _ _ hI
  rw [hn, hg, hf0, hf1] at hq
  rcases hh0.eq_or_lt with rfl | hh
  · simp at hq
    linarith
  rcases lt_or_ge h (2 / (1 + δ)) with hlt | hge
  · obtain ⟨ρ', α', β', ξ', hρ', hlt', -, hA', hU', -⟩ := hR h hh hlt
    have hle := (isLeast_decrease hL hδ.le hh hρ' hA'
      fun n g₀ g₁ d Δ H => (hU' n g₀ g₁ d Δ H).1).2 hC
    exact (one_div_lt_one_div_of_lt hρ' (hlt' hne)).trans_le hle
  · exfalso
    have hτ : 1 ≤ h * (1 + δ) - 1 := by
      rw [div_le_iff₀ hδ'] at hge; linarith
    obtain ⟨f, x, d, H, hne', hdec, -⟩ := exists_instance (ρ := h * (1 - δ)) hL hδ.le hh.ne'
      (attains_left hδ1 hh)
    have h1 := hC 2 f x d H
    have hN : 0 < ‖∇ f (next L h x d)‖ ^ 2 := by positivity
    rw [div_le_iff₀ hL, mul_assoc, mul_comm _ L, hdec, ← mul_assoc] at h1
    have h2 : 1 ≤ C * (h * (1 - δ)) := le_of_mul_le_mul_right (by linarith) hN
    have hp : 0 < h * (1 - δ) := mul_pos hh (by linarith)
    have hC0 : 0 < C := by
      by_contra hcon
      nlinarith [not_lt.1 hcon]
    have hsq : 1 ≤ (1 - h * (1 + δ)) ^ 2 := by nlinarith
    have h3 : C * (L / 2 - L * (1 - h * (1 + δ)) ^ 2 / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hC0.le (by nlinarith [mul_le_mul_of_nonneg_left hsq hL.le])
    have h4 : 0 < L * (1 - h * (1 + δ)) ^ 2 := by
      have : 0 < (1 - h * (1 + δ)) ^ 2 := by nlinarith
      positivity
    linarith

theorem best_gap (hL : 0 < L) (hδ : 0 < δ) (hhs : 0 < hs)
    (hhs2 : hs < 2 / (1 + δ)) (hρs : 0 < ρs)
    (hR : ∀ h, 0 < h → h < 2 / (1 + δ) → RegimeAt δ hs ρs h) :
    IsBestStep (GapBound L δ) hs := by
  have hδ' : 0 < 1 + δ := by linarith
  obtain ⟨ρ, α, β, ξ, hρ, -, hρe, hA, hU, -⟩ := hR hs hhs hhs2
  obtain rfl := hρe rfl
  refine ⟨1 / (ρ + 1 / 2), isLeast_gap hL hδ.le hhs hρ hA
    fun n g₀ g₁ d Δ H => (hU n g₀ g₁ d Δ H).1, fun h hh0 hne C hC => ?_⟩
  have big : 1 ≤ (1 - h * (1 + δ)) ^ 2 → 1 / (ρ + 1 / 2) < C := fun hτ => by
    obtain ⟨hI, hn, hg, hf0, hf1⟩ := quadratic_instance hL hδ.le h
    have hq := hC 2 _ _ _ hI
    rw [hn, hg, hf0, iInf_model hL] at hq
    have hC2 : 2 ≤ C := by
      have : L * 2 ≤ L * C := by nlinarith
      exact le_of_mul_le_mul_left this hL
    refine lt_of_lt_of_le ?_ hC2
    rw [div_lt_iff₀ (by linarith)]
    linarith
  rcases hh0.eq_or_lt with rfl | hh
  · exact big (by simp)
  rcases lt_or_ge h (2 / (1 + δ)) with hlt | hge
  · obtain ⟨ρ', α', β', ξ', hρ', hlt', -, hA', hU', -⟩ := hR h hh hlt
    have hle := (isLeast_gap hL hδ.le hh hρ' hA'
      fun n g₀ g₁ d Δ H => (hU' n g₀ g₁ d Δ H).1).2 hC
    exact (one_div_lt_one_div_of_lt (by linarith) (by linarith [hlt' hne])).trans_le hle
  · rw [div_le_iff₀ hδ'] at hge
    exact big (by nlinarith)

end Rates

section Geometry

variable {n : ℕ} {δ α β ξ : ℝ} {g₀ g₁ d : Space n}

theorem Shape.inner_err (H : Shape δ α β ξ g₀ g₁ d) :
    ⟪d - g₀, g₀⟫ = ξ * ‖g₀‖ ^ 2 := by rw [real_inner_comm, H.inner]

theorem Shape.inner_dir (H : Shape δ α β ξ g₀ g₁ d) :
    ⟪d - g₀, d⟫ = (ξ + δ ^ 2) * ‖g₀‖ ^ 2 := by
  have : ⟪d - g₀, d⟫ = ⟪d - g₀, g₀⟫ + ⟪d - g₀, d - g₀⟫ := by
    rw [← inner_add_right, add_sub_cancel]
  rw [this, H.inner_err, real_inner_self_eq_norm_sq, H.err]
  ring

/-- The Gram matrix of a worst case, up to the factor `‖g₀‖²`. -/
def shapeMatrix (δ α β ξ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, α + β * ξ, 1 + ξ;
     α + β * ξ, α ^ 2 + 2 * α * β * ξ + β ^ 2 * δ ^ 2, α + (α + β) * ξ + β * δ ^ 2;
     1 + ξ, α + (α + β) * ξ + β * δ ^ 2, 1 + 2 * ξ + δ ^ 2]

theorem Shape.gram_eq (H : Shape δ α β ξ g₀ g₁ d) :
    Matrix.gram ℝ ![g₀, g₁, d] = ‖g₀‖ ^ 2 • shapeMatrix δ α β ξ := by
  obtain ⟨e, rfl⟩ : ∃ e, d = g₀ + e := ⟨d - g₀, by abel⟩
  obtain ⟨hg, hE, hI⟩ := H
  have e2 : g₀ + e - g₀ = e := by abel
  rw [e2] at hg hE hI
  subst hg
  have hI' : ⟪e, g₀⟫ = ξ * ‖g₀‖ ^ 2 := by rw [real_inner_comm, hI]
  have n0 : ⟪g₀, g₀⟫ = ‖g₀‖ ^ 2 := real_inner_self_eq_norm_sq g₀
  have nE : ⟪e, e⟫ = δ ^ 2 * ‖g₀‖ ^ 2 := by rw [real_inner_self_eq_norm_sq, hE]
  ext i j
  rw [Matrix.gram_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, shapeMatrix,
      Matrix.of_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, n0, nE, hI, hI'] <;> ring

end Geometry

/-- The answer to the question on the worst-case error at the best stepsize. -/
theorem main : Statement := by
  intro δ hδ hδ1
  obtain ⟨hs, ρs, hhs, hhs2, hcub, hρs, hR⟩ := regime hδ hδ1
  refine ⟨hs, hhs, hhs2, hcub, fun L hL => ⟨⟨best_decrease hL hδ hδ1 hhs hhs2 hρs hR,
    best_gap hL hδ hhs hhs2 hρs hR⟩, fun h hh hh2 => ?_⟩⟩
  obtain ⟨ρ, α, β, ξ, hρ, -, -, hA, hU, hsign⟩ := hR h hh hh2
  have hD := isLeast_decrease hL hδ.le hh hρ hA fun n g₀ g₁ d Δ H => (hU n g₀ g₁ d Δ H).1
  have hG := isLeast_gap hL hδ.le hh hρ hA fun n g₀ g₁ d Δ H => (hU n g₀ g₁ d Δ H).1
  have shape : ∀ {n : ℕ} {f : Space n → ℝ} {x d : Space n}, IsWorst L δ h f x d →
      Shape δ α β ξ (∇ f x) (∇ f (next L h x d)) d := by
    intro n f x d hw
    rcases hw with ⟨H, hne, C, hC, heq⟩ | ⟨H, hne, C, hC, heq⟩
    · obtain rfl := hC.unique hD
      obtain ⟨-, hs⟩ := hU n _ _ _ _ (step_of_instance (h := h) hL H)
      refine hs ?_
      rw [div_eq_iff hL.ne'] at heq
      rw [heq]
      field_simp
    · obtain rfl := hC.unique hG
      obtain ⟨hb, hs⟩ := hU n _ _ _ _ (step_of_instance (h := h) hL H)
      refine hs ((criteria hL H hb).2 ?_)
      rw [div_eq_iff hL.ne'] at heq
      rw [heq]
      field_simp
  have pos : ∀ {n : ℕ} {f : Space n → ℝ} {x d : Space n}, IsWorst L δ h f x d →
      0 < ‖∇ f x‖ ^ 2 := by
    intro n f x d hw
    have hne : ∇ f (next L h x d) ≠ 0 := by
      rcases hw with hw | hw
      · exact hw.2.1
      · exact hw.2.1
    obtain ⟨hg, hE, -⟩ := shape hw
    have : ∇ f x ≠ 0 := by
      intro h0
      have hd : d = 0 := by simpa [h0] using hE
      exact hne (by rw [hg, h0, hd]; simp)
    positivity
  refine ⟨?_, fun n f x d hw => ?_, fun n m f x d f' x' d' hw hw' => ?_⟩
  · obtain ⟨f, x, d, H, hne, hdec, hgap⟩ := exists_instance hL hδ.le hh.ne' hA
    refine ⟨f, x, d, ⟨H, hne, _, hD, ?_⟩, ⟨H, hne, _, hG, ?_⟩⟩
    · rw [div_eq_iff hL.ne', mul_assoc, mul_comm _ L, hdec]
      field_simp
    · rw [div_eq_iff hL.ne', mul_assoc, mul_comm _ L, hgap]
      field_simp
  · have hS := shape hw
    have hp := pos hw
    have hdir := hS.inner_dir
    have herr : ‖d - ∇ f x‖ = δ * ‖∇ f x‖ := by
      have := hS.err
      rw [← mul_pow] at this
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this
    refine ⟨herr, ?_, ?_, ?_, fun hh' => ?_⟩
    · rw [hdir, ← neg_pos, ← neg_mul, mul_pos_iff_of_pos_right hp, neg_pos]
      rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact iff_of_true h1 h2
      · exact iff_of_false (not_lt.2 h1.ge) (not_lt.2 h2.ge)
      · exact iff_of_false (not_lt.2 h1.le) (not_lt.2 h2.le)
    · rw [hdir, mul_eq_zero_iff_right hp.ne']
      rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact iff_of_false h1.ne h2.ne
      · exact iff_of_true h1 h2
      · exact iff_of_false h1.ne' h2.ne'
    · rw [hdir, mul_pos_iff_of_pos_right hp]
      rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact iff_of_false (not_lt.2 h1.le) (not_lt.2 h2.le)
      · exact iff_of_false (not_lt.2 h1.le) (not_lt.2 h2.le)
      · exact iff_of_true h1 h2
    · have hξ : ξ + δ ^ 2 = 0 := by
        rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd hh' h2.ne
        · exact h1
        · exact absurd hh' h2.ne'
      have hval : ⟪d - ∇ f x, ∇ f x⟫ = -(δ ^ 2 * ‖∇ f x‖ ^ 2) := by
        rw [hS.inner_err]
        linear_combination (‖∇ f x‖ ^ 2) * hξ
      refine ⟨hval, ?_⟩
      rw [hval]
      have : 0 < δ ^ 2 * ‖∇ f x‖ ^ 2 := by positivity
      linarith
  · rw [gram, gram, (shape hw).gram_eq, (shape hw').gram_eq, smul_smul, smul_smul, mul_comm]

end InexactGradient
