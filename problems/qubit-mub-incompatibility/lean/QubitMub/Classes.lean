import QubitMub.Three

/-!
# Classes of pairs and their robustness

Lower bounds for the robustness, and a pair in the class of one arbitrary overlap.
-/

set_option autoImplicit false

open Matrix Complex ComplexConjugate
open scoped ComplexOrder InnerProductSpace

namespace QubitMub

theorem le_robustness_of_jointlyMeasurable {d : ℕ} {a b : Bases d}
    (h : JointlyMeasurable (depolarise (qMUBValue d) (measurement a))
      (depolarise (qMUBValue d) (measurement b))) :
    qMUBValue d ≤ robustness (measurement a) (measurement b) :=
  le_csSup (bddAbove_set _ _) ⟨qMUBValue_nonneg d, qMUBValue_le_one d, h⟩

/-- Every dimension: one arbitrary overlap, all the others at most `697 / 1000`. -/
theorem le_robustness_of_oneLarge {d : ℕ} (hd : 0 < d) (a b : Bases d) (i₀ j₀ : Fin d)
    (h : ∀ i j, ¬(i = i₀ ∧ j = j₀) → ‖⟪a i, b j⟫_ℂ‖ ≤ 697 / 1000) :
    qMUBValue d ≤ robustness (measurement a) (measurement b) :=
  le_robustness_of_jointlyMeasurable (jointlyMeasurable_of_oneLarge hd a b i₀ j₀ h)

/-- Every dimension: two overlaps at least `1 / √2` in different rows and columns, all the others at
most `681 / 1000`. -/
theorem le_robustness_of_twoLarge {d : ℕ} (hd : 0 < d) (a b : Bases d) {i₀ i₁ j₀ j₁ : Fin d}
    (hi : i₀ ≠ i₁) (hj : j₀ ≠ j₁) (h₀ : 1 / √2 ≤ ‖⟪a i₀, b j₀⟫_ℂ‖)
    (h₁ : 1 / √2 ≤ ‖⟪a i₁, b j₁⟫_ℂ‖)
    (h : ∀ i j, ¬(i = i₀ ∧ j = j₀) → ¬(i = i₁ ∧ j = j₁) → ‖⟪a i, b j⟫_ℂ‖ ≤ 681 / 1000) :
    qMUBValue d ≤ robustness (measurement a) (measurement b) :=
  le_robustness_of_jointlyMeasurable (jointlyMeasurable_of_twoLarge hd a b hi hj h₀ h₁ h)

/-- Dimension three: at least three overlaps above `1 / √2`. -/
theorem jointlyMeasurable_of_card (a b : Bases 3) (s : Finset (Fin 3 × Fin 3)) (hs : 3 ≤ s.card)
    (h : ∀ x ∈ s, 1 / √2 < ‖⟪a x.1, b x.2⟫_ℂ‖) :
    JointlyMeasurable (depolarise (qMUBValue 3) (measurement a))
      (depolarise (qMUBValue 3) (measurement b)) := by
  have hl : ∀ x ∈ s, 1 / 2 < normSq (overlap a b x.1 x.2) := fun x hx => le_normSq_overlap (h x hx)
  have hrow : ∀ x ∈ s, ∀ y ∈ s, x.1 = y.1 → x = y := by
    intro x hx y hy e
    by_contra hne
    have h2 : x.2 ≠ y.2 := fun e2 => hne (Prod.ext e e2)
    have h3 := normSq_add_le_row a b x.1 h2
    have h4 := hl y hy
    rw [← e] at h4
    linarith [hl x hx]
  have hcol : ∀ x ∈ s, ∀ y ∈ s, x.2 = y.2 → x = y := by
    intro x hx y hy e
    by_contra hne
    have h2 : x.1 ≠ y.1 := fun e2 => hne (Prod.ext e2 e)
    have h3 := normSq_add_le_col a b x.2 h2
    have h4 := hl y hy
    rw [← e] at h4
    linarith [hl x hx]
  have himg : s.image Prod.fst = Finset.univ := by
    refine Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) ?_)
    rw [Finset.card_image_of_injOn fun x hx y hy => hrow x hx y hy, Fintype.card_fin]
    exact hs
  have hex : ∀ i : Fin 3, ∃ j, (i, j) ∈ s := by
    intro i
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (himg ▸ Finset.mem_univ i)
    exact ⟨x.2, hx⟩
  choose f hf using hex
  have hinj : Function.Injective f := fun i j e =>
    congrArg Prod.fst (hcol _ (hf i) _ (hf j) e)
  exact jointlyMeasurable_of_threeLarge a b
    (Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)) fun i => (h _ (hf i)).le

/-- The overlaps of a pair in the class of `jointlyMeasurable_of_oneLarge`. -/
noncomputable def oneLargeMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(3 + 6 * I) / (7 * (√2 : ℝ)), (-6 + 2 * I) / (7 * (√2 : ℝ)), (2 - 3 * I) / (7 * (√2 : ℝ));
     (3 - 6 * I) / (7 * (√2 : ℝ)), (-6 - 2 * I) / (7 * (√2 : ℝ)), (2 + 3 * I) / (7 * (√2 : ℝ));
     2 / 7, 3 / 7, 6 / 7]

theorem normSq_oneLargeMatrix : ∀ i j, ¬(i = 2 ∧ j = 2) →
    normSq (oneLargeMatrix i j) ≤ 45 / 98 := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h7 : normSq (7 * ((√2 : ℝ) : ℂ)) = 98 := by
    rw [normSq_mul, normSq_ofReal, hs, show (7 : ℂ) = ((7 : ℝ) : ℂ) by norm_num, normSq_ofReal]
    norm_num
  have e : ∀ x y : ℝ, normSq (((x : ℂ) + (y : ℂ) * I) / (7 * ((√2 : ℝ) : ℂ))) =
      (x ^ 2 + y ^ 2) / 98 := fun x y => by
    rw [normSq_div, h7, normSq_add_mul_I]
  have e' : ∀ x : ℝ, normSq ((x : ℂ) / 7) = x ^ 2 / 49 := fun x => by
    rw [show (x : ℂ) / 7 = ((x / 7 : ℝ) : ℂ) by push_cast; ring, normSq_ofReal]
    ring
  have h00 : normSq (oneLargeMatrix 0 0) ≤ 45 / 98 := by
    have h := e 3 6
    push_cast at h
    exact h.le.trans (by norm_num)
  have h01 : normSq (oneLargeMatrix 0 1) ≤ 45 / 98 := by
    have h := e (-6) 2
    push_cast at h
    exact h.le.trans (by norm_num)
  have h02 : normSq (oneLargeMatrix 0 2) ≤ 45 / 98 := by
    have h := e 2 (-3)
    push_cast at h
    rw [neg_mul, ← sub_eq_add_neg] at h
    exact h.le.trans (by norm_num)
  have h10 : normSq (oneLargeMatrix 1 0) ≤ 45 / 98 := by
    have h := e 3 (-6)
    push_cast at h
    rw [neg_mul, ← sub_eq_add_neg] at h
    exact h.le.trans (by norm_num)
  have h11 : normSq (oneLargeMatrix 1 1) ≤ 45 / 98 := by
    have h := e (-6) (-2)
    push_cast at h
    rw [neg_mul, ← sub_eq_add_neg] at h
    exact h.le.trans (by norm_num)
  have h12 : normSq (oneLargeMatrix 1 2) ≤ 45 / 98 := by
    have h := e 2 3
    push_cast at h
    exact h.le.trans (by norm_num)
  have h20 : normSq (oneLargeMatrix 2 0) ≤ 45 / 98 := by
    have h := e' 2
    push_cast at h
    exact h.le.trans (by norm_num)
  have h21 : normSq (oneLargeMatrix 2 1) ≤ 45 / 98 := by
    have h := e' 3
    push_cast at h
    exact h.le.trans (by norm_num)
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h02
  · exact h10
  · exact h11
  · exact h12
  · exact h20
  · exact h21
  · exact absurd ⟨rfl, rfl⟩ hij

/-- A pair with exactly one overlap above `1 / √2`, all the others at most `697 / 1000`. -/
theorem exists_oneLarge : ∃ a b : Bases 3, 1 / √2 < ‖⟪a 2, b 2⟫_ℂ‖ ∧
    ∀ i j, ¬(i = 2 ∧ j = 2) → ‖⟪a i, b j⟫_ℂ‖ ≤ 697 / 1000 := by
  set v : Fin 3 → EuclideanSpace ℂ (Fin 3) := fun j =>
    WithLp.toLp 2 fun i => oneLargeMatrix i j with hv
  have hs : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, ofReal_eq_zero]
    positivity
  have hI : I ^ 2 = -1 := I_sq
  have c2 : conj (2 : ℂ) = 2 := conj_ofNat 2
  have c3 : conj (3 : ℂ) = 3 := conj_ofNat 3
  have c6 : conj (6 : ℂ) = 6 := conj_ofNat 6
  have c7 : conj (7 : ℂ) = 7 := conj_ofNat 7
  have ho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hv, EuclideanSpace.inner_toLp_toLp]
    fin_cases i <;> fin_cases j <;>
      simp [oneLargeMatrix, dotProduct, Fin.sum_univ_three, c2, c3, c6, c7] <;> field_simp <;>
      ring_nf <;> simp [hs, hI] <;> norm_num
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin 3)) (ι := Fin 3) (by simp) (v := v) (s := Set.univ)
    (ho.comp _ Subtype.val_injective)
  have hab : ∀ i j, ⟪(EuclideanSpace.basisFun (Fin 3) ℂ) i, b j⟫_ℂ = oneLargeMatrix i j := by
    intro i j
    rw [hb j (Set.mem_univ j), EuclideanSpace.basisFun_inner]
  refine ⟨EuclideanSpace.basisFun (Fin 3) ℂ, b, ?_, fun i j hij => ?_⟩
  · rw [hab, show oneLargeMatrix 2 2 = ((6 / 7 : ℝ) : ℂ) by simp [oneLargeMatrix], norm_real,
      Real.norm_of_nonneg (by norm_num), div_lt_iff₀ (by positivity)]
    have : 7 / 5 ≤ √2 := by rw [Real.le_sqrt' (by norm_num)]; norm_num
    linarith
  · rw [hab]
    have h := normSq_oneLargeMatrix i j hij
    rw [normSq_eq_norm_sq] at h
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    exact h.trans (by norm_num)

end QubitMub
