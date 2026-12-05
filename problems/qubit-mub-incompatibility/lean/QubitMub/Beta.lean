import QubitMub.BetaFrame
import QubitMub.BetaNumbers
import QubitMub.BetaWeights
import QubitMub.Three

/-!
# Dimension three: two large overlaps with a third one at least `√(93 / 200)` beside the smaller
-/

set_option autoImplicit false

open Matrix Complex ComplexConjugate
open scoped ComplexOrder InnerProductSpace

namespace QubitMub

/-- The family with rays in the parameters of the corner. -/
theorem jointlyMeasurable_of_rayConditions (a b : Bases 3) {u r k e g M₀ M₁ : ℝ}
    (h22 : normSq (overlap a b 2 2) = 1 - u) (h21 : normSq (overlap a b 2 1) = r)
    (h11 : normSq (overlap a b 1 1) = 1 / 2 + k) (h02 : normSq (overlap a b 0 2) = u / 2 + e)
    (hu' : u ≤ 1 / 2) (hg : g = √2 + (M₀ + M₁) / 2) (hM₀ : 0 ≤ M₀) (hM₀' : M₀ ≤ 9 / 500)
    (hM₁ : 0 ≤ M₁) (hM₁' : M₁ ≤ 9 / 500)
    (d₀ : 0 ≤ (1 - ‖overlap a b 0 0‖) * (1 - g * ‖overlap a b 0 0‖) + M₀ * ‖overlap a b 0 0‖)
    (d₁ : 0 ≤ (1 - ‖overlap a b 1 1‖) * (1 - g * ‖overlap a b 1 1‖) + M₁ * ‖overlap a b 1 1‖)
    (o₀ : g ^ 2 * normSq (overlap a b 0 1) ≤ (1 - M₀) * (1 - M₁))
    (o₁ : g ^ 2 * normSq (overlap a b 1 0) ≤ (1 - M₀) * (1 - M₁))
    (h : RayConditions u r k e g M₀ M₁) :
    JointlyMeasurable (depolarise (qMUBValue 3) (measurement a))
      (depolarise (qMUBValue 3) (measurement b)) := by
  obtain ⟨t, ht, ht', l₀, l₁, k₀, k₁, c⟩ := h
  obtain ⟨p, hp⟩ : ∃ p : Fin 3 → Fin 3 → ℝ, ∀ i j, p i j = normSq (overlap a b i j) :=
    ⟨_, fun _ _ => rfl⟩
  have row : ∀ i, p i 0 + p i 1 + p i 2 = 1 := fun i => by
    rw [hp, hp, hp, ← sum_normSq_overlap a b i, Fin.sum_univ_three]
  have col : ∀ j, p 0 j + p 1 j + p 2 j = 1 := fun j => by
    rw [hp, hp, hp, ← sum_normSq_overlap' a b j, Fin.sum_univ_three]
  have r0 := row 0
  have r1 := row 1
  have c0 := col 0
  have c1 := col 1
  have c2 := col 2
  rw [← hp] at h22 h21 h11 h02 o₀ o₁
  have h12 : p 1 2 = u / 2 - e := by linarith
  have h01 : p 0 1 = 1 / 2 - k - r := by linarith
  have h00 : p 0 0 = 1 / 2 + k + r - u / 2 - e := by linarith
  have h10 : p 1 0 = 1 / 2 - k - u / 2 + e := by linarith
  have h20 : p 2 0 = u - r := by linarith
  refine jointlyMeasurable_of_rays a b hp hg hM₀ hM₁ ht (by linarith) (by linarith) h22 hu' d₀ d₁
    o₀ o₁ ?_ ?_ ?_ ?_ ?_
  · rw [h20, h02, h12, h01, h10, h11, h00]
    linarith
  · rw [h21, h02, h12, h01, h10, h11, h00]
    linarith
  · rw [h20, h21, h02, h01, h10, h11, h00]
    linarith
  · rw [h20, h21, h12, h01, h10, h11, h00]
    linarith
  · intro hu0
    rw [h20, h21, h02, h12]
    refine (c hu0).trans_eq ?_
    have e1 : (1 - 2 * (u / 2 + e)) * (1 - 2 * (u / 2 - e)) = (1 - u) ^ 2 - 4 * e ^ 2 := by ring
    have e2 : (1 - 2 * (u - r)) * (1 - 2 * r) = (1 - u) ^ 2 - (u - 2 * r) ^ 2 := by ring
    have e3 : (1 - 2 * r) * (u - r) + (1 - 2 * (u - r)) * r = u * (1 - u) + (u - 2 * r) ^ 2 := by
      ring
    have e4 : (1 - 2 * (u / 2 - e)) * (u / 2 + e) + (1 - 2 * (u / 2 + e)) * (u / 2 - e) =
        u * (1 - u) + 4 * e ^ 2 := by ring
    rw [e1, e2, e3, e4]

/-- The overlaps of the second and third vectors are large, and the first vector of `a` has an
overlap at least `√(93 / 200)` with the second vector of `b`. -/
theorem jointlyMeasurable_of_betaCorner (a b : Bases 3) (h1 : 1 / 2 ≤ normSq (overlap a b 1 1))
    (h12 : normSq (overlap a b 1 1) ≤ normSq (overlap a b 2 2))
    (h01 : 93 / 200 ≤ normSq (overlap a b 0 1)) :
    JointlyMeasurable (depolarise (qMUBValue 3) (measurement a))
      (depolarise (qMUBValue 3) (measurement b)) := by
  -- the triangle inequality of the last two columns
  have hph : (normSq (overlap a b 0 1) * normSq (overlap a b 0 2) +
      normSq (overlap a b 1 1) * normSq (overlap a b 1 2) -
      normSq (overlap a b 2 1) * normSq (overlap a b 2 2)) ^ 2 ≤
      4 * (normSq (overlap a b 0 1) * normSq (overlap a b 0 2)) *
        (normSq (overlap a b 1 1) * normSq (overlap a b 1 2)) := by
    have hU' : (overlap a b)ᴴ * overlap a b = 1 :=
      mul_eq_one_comm.1 (overlap_mul_conjTranspose a b)
    have h := congrFun (congrFun hU' 2) 1
    simp only [mul_apply, conjTranspose_apply, Fin.sum_univ_three, star_def] at h
    rw [one_apply_ne (by decide)] at h
    have hb := phase_bound (conj (overlap a b 0 2) * overlap a b 0 1)
      (-(conj (overlap a b 1 2) * overlap a b 1 1))
    have e : conj (overlap a b 0 2) * overlap a b 0 1 -
        -(conj (overlap a b 1 2) * overlap a b 1 1) =
        -(conj (overlap a b 2 2) * overlap a b 2 1) := by
      linear_combination h
    rw [e] at hb
    simp only [normSq_neg, normSq_mul, normSq_conj] at hb
    linarith
  have row : ∀ i, normSq (overlap a b i 0) + normSq (overlap a b i 1) +
      normSq (overlap a b i 2) = 1 := fun i => by
    rw [← sum_normSq_overlap a b i, Fin.sum_univ_three]
  have col : ∀ j, normSq (overlap a b 0 j) + normSq (overlap a b 1 j) +
      normSq (overlap a b 2 j) = 1 := fun j => by
    rw [← sum_normSq_overlap' a b j, Fin.sum_univ_three]
  have r0 := row 0
  have r1 := row 1
  have r2 := row 2
  have c1 := col 1
  have c2 := col 2
  have n00 := normSq_nonneg (overlap a b 0 0)
  have n10 := normSq_nonneg (overlap a b 1 0)
  have n20 := normSq_nonneg (overlap a b 2 0)
  have n02 := normSq_nonneg (overlap a b 0 2)
  have n12 := normSq_nonneg (overlap a b 1 2)
  have n21 := normSq_nonneg (overlap a b 2 1)
  obtain ⟨k, hk⟩ : ∃ k, normSq (overlap a b 1 1) = 1 / 2 + k :=
    ⟨normSq (overlap a b 1 1) - 1 / 2, by ring⟩
  obtain ⟨r, hr⟩ : ∃ r, normSq (overlap a b 2 1) = r := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, normSq (overlap a b 2 2) = 1 - u :=
    ⟨1 - normSq (overlap a b 2 2), by ring⟩
  obtain ⟨e, he⟩ : ∃ e, normSq (overlap a b 0 2) = u / 2 + e :=
    ⟨normSq (overlap a b 0 2) - u / 2, by ring⟩
  have p12 : normSq (overlap a b 1 2) = u / 2 - e := by linarith
  have p01 : normSq (overlap a b 0 1) = 1 / 2 - k - r := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hkr : k + r ≤ 7 / 200 := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hu' : u ≤ 1 / 2 := by linarith
  have hru : r ≤ u := by linarith
  rw [p01, he, hk, p12, hr, hu] at hph
  obtain ⟨hE, hEn⟩ := corner_bound hu0 hu' hr0 hru hk0 hkr hph
  have hn1 : ‖overlap a b 1 1‖ ^ 2 = 1 / 2 + k := by rw [← normSq_eq_norm_sq, hk]
  have hb1 := norm_overlap_le_one a b 1 1
  have ha1 := norm_overlap_le_one a b 0 0
  have hb0 := norm_nonneg (overlap a b 1 1)
  have ha0 := norm_nonneg (overlap a b 0 0)
  have hbp : 0 < ‖overlap a b 1 1‖ := by nlinarith
  obtain ⟨g, M, hg, hg1, hM, hM0, hMk, hgG, hg2, hcell⟩ :=
    one_weight hb0 hb1 hk0 (by linarith) hn1
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  rcases le_total (g * ‖overlap a b 0 0‖) 1 with hcase | hcase
  · -- one weight
    refine jointlyMeasurable_of_rayConditions a b hu hr hk he hu' (g := g) (M₀ := 0) (M₁ := M)
      (by rw [zero_add]; exact hg) le_rfl (by norm_num) hM0 (by linarith) ?_ ?_ ?_ ?_
      (rayConditions_one hu0 hu' hr0 hru hk0 hkr (by linarith) (by linarith) (by linarith) hE hg0
        hgG hg2 hM0 hMk)
    · rw [zero_mul, add_zero]
      exact mul_nonneg (by linarith) (by linarith)
    · apply le_of_eq
      rw [hM]
      field_simp
      ring
    · rw [sub_zero, one_mul]
      exact (mul_le_mul_of_nonneg_left (by rw [hn1]; linarith) (sq_nonneg g)).trans hcell
    · rw [sub_zero, one_mul]
      exact (mul_le_mul_of_nonneg_left (by rw [hn1]; linarith) (sq_nonneg g)).trans hcell
  · -- two weights
    have hap : 0 < ‖overlap a b 0 0‖ := by
      rcases ha0.eq_or_lt with h | h
      · rw [← h, mul_zero] at hcase
        linarith
      · exact h
    have hna : ‖overlap a b 0 0‖ ^ 2 = normSq (overlap a b 0 0) := (normSq_eq_norm_sq _).symm
    have hbs : √2 / 2 ≤ ‖overlap a b 1 1‖ := by
      refine abs_le_of_sq_le_sq' ?_ hb0 |>.2
      rw [div_pow, Real.sq_sqrt (by norm_num), hn1]
      linarith
    obtain ⟨g', M₀, M₁, hg', hM₀, hM₀', hM₁, hM₁', hgG', e₀, e₁, hoff⟩ :=
      two_weights (p := min (1 - ‖overlap a b 0 0‖ ^ 2) (1 - ‖overlap a b 1 1‖ ^ 2)) hap hbs
        (by rw [hna]; linarith) (by rw [hn1]; linarith) hg1 hcase (min_le_left _ _)
        (min_le_right _ _) (le_min (by rw [hna]; linarith) (by rw [hn1]; linarith))
    have hg'0 : 0 ≤ g' := by rw [hg']; positivity
    -- the column of the pivot is short in the first row
    have hq : u / 2 + e ≤ 17 / 400 := by
      have h2 : 1 ≤ (g * ‖overlap a b 0 0‖) ^ 2 := one_le_pow₀ hcase
      rw [mul_pow, hna] at h2
      have h3 : g ^ 2 * normSq (overlap a b 0 0) ≤ (2 + 71 / 100 * k) * normSq (overlap a b 0 0) :=
        mul_le_mul_of_nonneg_right hg2 n00
      have h4 : k * normSq (overlap a b 0 0) ≤ k * (107 / 200) :=
        mul_le_mul_of_nonneg_left (by linarith) hk0
      linarith
    refine jointlyMeasurable_of_rayConditions a b hu hr hk he hu' hg' hM₀ hM₀' hM₁ hM₁' ?_ ?_ ?_ ?_
      (rayConditions_two hu0 hu' hr0 hru hk0 hkr (by linarith) (by linarith) hE hEn hq hg'0
        hgG' hM₀ hM₀' hM₁ hM₁')
    · apply le_of_eq
      rw [e₀]
      field_simp
      ring
    · apply le_of_eq
      rw [e₁]
      field_simp
      ring
    · refine (mul_le_mul_of_nonneg_left (le_min ?_ ?_) (sq_nonneg g')).trans hoff
      · rw [hna]; linarith
      · rw [hn1]; linarith
    · refine (mul_le_mul_of_nonneg_left (le_min ?_ ?_) (sq_nonneg g')).trans hoff
      · rw [hna]; linarith [col 0]
      · rw [hn1]; linarith

/-- Joint measurability is symmetric. -/
theorem JointlyMeasurable.swap {d m n : ℕ} {A : Fin m → Matrix (Fin d) (Fin d) ℂ}
    {B : Fin n → Matrix (Fin d) (Fin d) ℂ} (h : JointlyMeasurable A B) : JointlyMeasurable B A := by
  obtain ⟨G, hG, hA, hB⟩ := h
  exact ⟨fun i j => G j i, fun i j => hG j i, hB, hA⟩

private theorem beta_row (a b : Bases 3) (σ : Equiv.Perm (Fin 3)) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hj : 1 / √2 ≤ ‖⟪a j, b (σ j)⟫_ℂ‖)
    (hle : ‖⟪a j, b (σ j)⟫_ℂ‖ ≤ ‖⟪a k, b (σ k)⟫_ℂ‖) (hp : 93 / 200 ≤ ‖⟪a i, b (σ j)⟫_ℂ‖ ^ 2) :
    JointlyMeasurable (depolarise (qMUBValue 3) (measurement a))
      (depolarise (qMUBValue 3) (measurement b)) := by
  obtain ⟨ρ, h0, h1, h2⟩ : ∃ ρ : Equiv.Perm (Fin 3), ρ 0 = i ∧ ρ 1 = j ∧ ρ 2 = k := by
    have hinj : Function.Injective ![i, j, k] := by
      intro x y h
      fin_cases x <;> fin_cases y <;> first
        | rfl
        | exact absurd h hij
        | exact absurd h hik
        | exact absurd h hjk
        | exact absurd h hij.symm
        | exact absurd h hik.symm
        | exact absurd h hjk.symm
    exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), rfl, rfl, rfl⟩
  have ho : ∀ x y, normSq (overlap (a.reindex ρ.symm) (b.reindex (ρ.trans σ).symm) x y) =
      ‖⟪a (ρ x), b (σ (ρ y))⟫_ℂ‖ ^ 2 := fun x y => by
    rw [normSq_eq_norm_sq, overlap_eq_inner, OrthonormalBasis.reindex_apply,
      OrthonormalBasis.reindex_apply, Equiv.symm_symm, Equiv.symm_symm, Equiv.trans_apply]
  refine jointlyMeasurable_of_reindex ρ.symm (ρ.trans σ).symm
    (jointlyMeasurable_of_betaCorner _ _ ?_ ?_ ?_)
  · rw [ho, h1]
    have h := pow_le_pow_left₀ (by positivity) hj 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h
  · rw [ho, ho, h1, h2]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  · rw [ho, h0, h1]
    exact hp

/-- Dimension three: two overlaps of at least `1 / √2` at `(j, σ j)` and `(k, σ k)`, the first not
larger than the second, and `|u_iσj|^2 ≥ 93 / 200` or `|u_jσi|^2 ≥ 93 / 200` for the third index
`i`. -/
theorem jointlyMeasurable_of_beta (a b : Bases 3) (σ : Equiv.Perm (Fin 3)) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hj : 1 / √2 ≤ ‖⟪a j, b (σ j)⟫_ℂ‖)
    (hle : ‖⟪a j, b (σ j)⟫_ℂ‖ ≤ ‖⟪a k, b (σ k)⟫_ℂ‖)
    (hp : 93 / 200 ≤ ‖⟪a i, b (σ j)⟫_ℂ‖ ^ 2 ∨ 93 / 200 ≤ ‖⟪a j, b (σ i)⟫_ℂ‖ ^ 2) :
    JointlyMeasurable (depolarise (qMUBValue 3) (measurement a))
      (depolarise (qMUBValue 3) (measurement b)) := by
  rcases hp with hp | hp
  · exact beta_row a b σ hij hik hjk hj hle hp
  · refine (beta_row b a σ.symm (i := σ i) (j := σ j) (k := σ k) (σ.injective.ne hij)
      (σ.injective.ne hik) (σ.injective.ne hjk) ?_ ?_ ?_).swap
    · rw [Equiv.symm_apply_apply, norm_inner_symm]
      exact hj
    · rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, norm_inner_symm, norm_inner_symm (b _)]
      exact hle
    · rw [Equiv.symm_apply_apply, norm_inner_symm]
      exact hp

end QubitMub
