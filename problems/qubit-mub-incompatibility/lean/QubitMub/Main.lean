import QubitMub.Beta
import QubitMub.Classes

/-!
# The main theorems
-/

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder InnerProductSpace

namespace QubitMub

/-- Every pair of orthonormal bases of `ℂ³`. -/
theorem jointlyMeasurable_three (a b : Bases 3) :
    JointlyMeasurable (depolarise (qMUBValue 3) (measurement a))
      (depolarise (qMUBValue 3) (measurement b)) := by
  by_cases h : AtMostOneLarge a b
  · exact jointlyMeasurable_of_atMostOneLarge a b h
  have key : ∀ i₁ j₁ i₂ j₂, i₁ ≠ i₂ → j₁ ≠ j₂ → 1 / √2 < ‖⟪a i₁, b j₁⟫_ℂ‖ →
      ‖⟪a i₁, b j₁⟫_ℂ‖ ≤ ‖⟪a i₂, b j₂⟫_ℂ‖ →
      JointlyMeasurable (depolarise (qMUBValue 3) (measurement a))
        (depolarise (qMUBValue 3) (measurement b)) := by
    intro i₁ j₁ i₂ j₂ hi hj hl hle
    obtain ⟨σ, hσ₁, hσ₂⟩ : ∃ σ : Equiv.Perm (Fin 3), σ i₁ = j₁ ∧ σ i₂ = j₂ := by
      refine ⟨(Equiv.swap i₁ j₁).trans (Equiv.swap (Equiv.swap i₁ j₁ i₂) j₂), ?_, ?_⟩
      · rw [Equiv.trans_apply, Equiv.swap_apply_left]
        refine Equiv.swap_apply_of_ne_of_ne (fun e => hi ?_) hj
        exact (Equiv.swap i₁ j₁).injective ((Equiv.swap_apply_left _ _).trans e)
      · rw [Equiv.trans_apply, Equiv.swap_apply_left]
    obtain ⟨i, hi₁, hi₂⟩ : ∃ i : Fin 3, i ≠ i₁ ∧ i ≠ i₂ := by
      obtain ⟨i, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := ({i₁, i₂} : Finset (Fin 3))) (t := Finset.univ)
        (lt_of_le_of_lt Finset.card_le_two (by simp))
      exact ⟨i, by simpa using hi.2⟩
    subst hσ₁ hσ₂
    by_cases hb : 93 / 200 ≤ ‖⟪a i, b (σ i₁)⟫_ℂ‖ ^ 2 ∨ 93 / 200 ≤ ‖⟪a i₁, b (σ i)⟫_ℂ‖ ^ 2
    · exact jointlyMeasurable_of_beta a b σ hi₁ hi₂ hi hl.le hle hb
    · rw [not_or, not_le, not_le] at hb
      exact jointlyMeasurable_of_alpha a b σ hi₁ hi₂ hi hl.le hle hb.1.le hb.2.le
  simp only [AtMostOneLarge, not_forall] at h
  obtain ⟨i₁, j₁, i₂, j₂, h₁, h₂, hne⟩ := h
  have g₁ := le_normSq_overlap h₁
  have g₂ := le_normSq_overlap h₂
  have hi : i₁ ≠ i₂ := by
    rintro rfl
    have := normSq_add_le_row a b i₁ (j := j₁) (j' := j₂) fun e => hne ⟨rfl, e⟩
    linarith
  have hj : j₁ ≠ j₂ := by
    rintro rfl
    have := normSq_add_le_col a b j₁ (i := i₁) (i' := i₂) hi
    linarith
  rcases le_total ‖⟪a i₁, b j₁⟫_ℂ‖ ‖⟪a i₂, b j₂⟫_ℂ‖ with hle | hle
  · exact key _ _ _ _ hi hj h₁ hle
  · exact key _ _ _ _ hi.symm hj.symm h₂ hle

/-- The lower bound for the robustness of every pair of orthonormal bases of `ℂ³`. -/
theorem le_robustness_three (a b : Bases 3) :
    qMUBValue 3 ≤ robustness (measurement a) (measurement b) :=
  le_robustness_of_jointlyMeasurable (jointlyMeasurable_three a b)

/-- The number of Eq. (80) is the least robustness of the pairs of orthonormal bases of `ℂ³`, and
every pair qMUB attains it. -/
theorem main : Statement := by
  refine ⟨jointlyMeasurable_three, fun a b hab => robustness_of_isQMUB hab, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := exists_isQMUB
    exact ⟨a, b, (robustness_of_isQMUB hab).symm⟩
  · rintro r ⟨a, b, rfl⟩
    exact le_robustness_three a b

/-- Every pair qMUB has the least robustness among all pairs of orthonormal bases of `ℂ³`. -/
theorem robustness_le_of_isQMUB {a b : Bases 3} (hab : IsQMUB a b) (a' b' : Bases 3) :
    robustness (measurement a) (measurement b) ≤ robustness (measurement a') (measurement b') := by
  rw [robustness_of_isQMUB hab]
  exact le_robustness_three a' b'

/-- The two classes in every dimension. -/
theorem mainEvery : StatementEvery := by
  refine ⟨fun d a b i₀ j₀ h => ?_, fun d a b i₀ i₁ j₀ j₁ hi hj h₀ h₁ h => ?_⟩
  · have k := jointlyMeasurable_of_oneLarge i₀.pos a b i₀ j₀ h
    exact ⟨k, le_robustness_of_jointlyMeasurable k⟩
  · have k := jointlyMeasurable_of_twoLarge i₀.pos a b hi hj h₀ h₁ h
    exact ⟨k, le_robustness_of_jointlyMeasurable k⟩

end QubitMub
