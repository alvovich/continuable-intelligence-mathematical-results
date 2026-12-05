import QubitMub.Pivot
import QubitMub.Dual

/-!
# Pairs of bases of `ℂ³` with at most one large overlap
-/

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder InnerProductSpace

namespace QubitMub

/-- At most one pair `(i, j)` has `|⟨a_i, b_j⟩| > 1 / √2`. -/
def AtMostOneLarge {d : ℕ} (a b : Bases d) : Prop :=
  ∀ i j i' j', 1 / √2 < ‖⟪a i, b j⟫_ℂ‖ → 1 / √2 < ‖⟪a i', b j'⟫_ℂ‖ → i = i' ∧ j = j'

/-- Relabelling of outcomes. -/
theorem jointlyMeasurable_of_reindex {d : ℕ} {η : ℝ} {a b : Bases d} (σ τ : Equiv.Perm (Fin d))
    (h : JointlyMeasurable (depolarise η (measurement (a.reindex σ)))
      (depolarise η (measurement (b.reindex τ)))) :
    JointlyMeasurable (depolarise η (measurement a)) (depolarise η (measurement b)) := by
  obtain ⟨G, hG, hA, hB⟩ := h
  have e : ∀ (c : Bases d) (π : Equiv.Perm (Fin d)) (i : Fin d),
      depolarise η (measurement (c.reindex π)) (π i) = depolarise η (measurement c) i :=
    fun c π i => by
      rw [depolarise_measurement, depolarise_measurement, measurement, measurement,
        OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply]
  refine ⟨fun i j => G (σ i) (τ j), fun i j => hG _ _, fun i => ?_, fun j => ?_⟩
  · rw [Equiv.sum_comp τ (fun j => G (σ i) j), hA, e]
  · rw [Equiv.sum_comp σ (fun i => G i (τ j)), hB, e]

/-- Joint measurability in the class. -/
theorem jointlyMeasurable_of_atMostOneLarge (a b : Bases 3) (h : AtMostOneLarge a b) :
    JointlyMeasurable (depolarise (qMUBValue 3) (measurement a))
      (depolarise (qMUBValue 3) (measurement b)) := by
  by_cases hl : ∃ i j, 1 / √2 < ‖⟪a i, b j⟫_ℂ‖
  · obtain ⟨i₀, j₀, hij⟩ := hl
    refine jointlyMeasurable_of_reindex (Equiv.swap i₀ 2) (Equiv.swap j₀ 2)
      (jointlyMeasurable_of_pivot _ _ ?_ ?_)
    · refine le_normSq_overlap ?_
      rw [OrthonormalBasis.reindex_apply, OrthonormalBasis.reindex_apply, Equiv.symm_swap,
        Equiv.symm_swap, Equiv.swap_apply_right, Equiv.swap_apply_right]
      exact hij
    · intro i j hne
      refine normSq_overlap_le fun hlt => hne ?_
      rw [OrthonormalBasis.reindex_apply, OrthonormalBasis.reindex_apply, Equiv.symm_swap,
        Equiv.symm_swap] at hlt
      obtain ⟨h1, h2⟩ := h _ _ _ _ hlt hij
      constructor
      · exact (Equiv.swap i₀ 2).injective (h1.trans (Equiv.swap_apply_right i₀ 2).symm)
      · exact (Equiv.swap j₀ 2).injective (h2.trans (Equiv.swap_apply_right j₀ 2).symm)
  · push Not at hl
    exact jointlyMeasurable_of_small (by norm_num) a b fun i j =>
      normSq_overlap_le (not_lt.2 (hl i j))

theorem qMUBValue_nonneg (d : ℕ) : 0 ≤ qMUBValue d := by
  rw [qMUBValue]
  positivity

theorem qMUBValue_le_one (d : ℕ) : qMUBValue d ≤ 1 := by
  have h : √2 / (d + √2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) d]
  rw [qMUBValue]
  linarith

theorem bddAbove_set {d m n : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (B : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    BddAbove {η : ℝ | 0 ≤ η ∧ η ≤ 1 ∧ JointlyMeasurable (depolarise η A) (depolarise η B)} :=
  ⟨1, fun _ h => h.2.1⟩

/-- The lower bound for the robustness in the class. -/
theorem le_robustness (a b : Bases 3) (h : AtMostOneLarge a b) :
    qMUBValue 3 ≤ robustness (measurement a) (measurement b) :=
  le_csSup (bddAbove_set _ _)
    ⟨qMUBValue_nonneg 3, qMUBValue_le_one 3, jointlyMeasurable_of_atMostOneLarge a b h⟩

theorem large_of_isQMUB {a b : Bases 3} (hab : IsQMUB a b) {i j : Fin 3}
    (h : 1 / √2 < ‖⟪a i, b j⟫_ℂ‖) : i = 2 ∧ j = 2 := by
  have h0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  rw [hab] at h
  fin_cases i <;> fin_cases j <;>
    simp [qMUBMatrix, abs_of_nonneg h0, h0.not_gt] at h ⊢

/-- A pair qMUB has only one large overlap. -/
theorem atMostOneLarge_of_isQMUB {a b : Bases 3} (hab : IsQMUB a b) : AtMostOneLarge a b := by
  intro i j i' j' h h'
  obtain ⟨rfl, rfl⟩ := large_of_isQMUB hab h
  obtain ⟨rfl, rfl⟩ := large_of_isQMUB hab h'
  exact ⟨rfl, rfl⟩

/-- The robustness of a pair qMUB. -/
theorem robustness_of_isQMUB {a b : Bases 3} (hab : IsQMUB a b) :
    robustness (measurement a) (measurement b) = qMUBValue 3 := by
  refine le_antisymm ?_ (le_robustness a b (atMostOneLarge_of_isQMUB hab))
  refine csSup_le ⟨qMUBValue 3, qMUBValue_nonneg 3, qMUBValue_le_one 3,
    jointlyMeasurable_of_atMostOneLarge a b (atMostOneLarge_of_isQMUB hab)⟩ ?_
  exact fun η h => le_of_jointlyMeasurable hab h.2.2

/-- A pair qMUB exists. -/
theorem exists_isQMUB : ∃ a b : Bases 3, IsQMUB a b := by
  set v : Fin 3 → EuclideanSpace ℂ (Fin 3) := fun j => WithLp.toLp 2 fun i => qMUBMatrix i j with hv
  have hs : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, ofReal_eq_zero]
    positivity
  have ho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hv, EuclideanSpace.inner_toLp_toLp]
    fin_cases i <;> fin_cases j <;>
      simp [qMUBMatrix, dotProduct, Fin.sum_univ_three] <;> field_simp <;>
      simp [pow_two, hs] <;> norm_num
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin 3)) (ι := Fin 3) (by simp) (v := v) (s := Set.univ)
    (ho.comp _ Subtype.val_injective)
  refine ⟨EuclideanSpace.basisFun (Fin 3) ℂ, b, fun i j => ?_⟩
  rw [hb j (Set.mem_univ j), EuclideanSpace.basisFun_inner]

/-- For every pair of orthonormal bases of `ℂ³` with at most one overlap above `1 / √2`, the pair
depolarised with the number of Eq. (80) is jointly measurable; every pair qMUB belongs to this class
and has exactly this robustness; so this number is the least robustness in the class. -/
theorem atMostOneLarge_isLeast :
    (∀ a b : Bases 3, AtMostOneLarge a b →
      JointlyMeasurable (depolarise (qMUBValue 3) (measurement a))
        (depolarise (qMUBValue 3) (measurement b))) ∧
    (∀ a b : Bases 3, IsQMUB a b →
      AtMostOneLarge a b ∧ robustness (measurement a) (measurement b) = qMUBValue 3) ∧
    IsLeast {r : ℝ | ∃ a b : Bases 3, AtMostOneLarge a b ∧
      r = robustness (measurement a) (measurement b)} (qMUBValue 3) := by
  refine ⟨jointlyMeasurable_of_atMostOneLarge,
    fun a b hab => ⟨atMostOneLarge_of_isQMUB hab, robustness_of_isQMUB hab⟩, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := exists_isQMUB
    exact ⟨a, b, atMostOneLarge_of_isQMUB hab, (robustness_of_isQMUB hab).symm⟩
  · rintro r ⟨a, b, h, rfl⟩
    exact le_robustness a b h

end QubitMub
