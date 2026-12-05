import CompletionThreshold.Main
import CompletionThreshold.Complexity

set_option autoImplicit false

/-!
# Sanity checks for the definitions
-/

namespace CompletionThreshold

/-- The empty graph on two vertices: the maximum independent set is the set of both vertices. -/
theorem isMaximum_two : (⊥ : SimpleGraph (Fin 2)).IsMaximumIndepSet Finset.univ :=
  ⟨fun _ _ _ _ _ h => h, fun _ _ => Finset.card_le_univ _⟩

/-- For two vertices without edges there is a spurious second-order critical point if and only if
`ε ≤ 1 / 3`. -/
theorem two_vertices {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (∃ u, SecondOrderCritical (objective (⊥ : SimpleGraph (Fin 2)) Finset.univ ε) u ∧
      Spurious Finset.univ u) ↔ ε ≤ 1 / 3 := by
  obtain ⟨τ, -, heven, -, h⟩ := main
  have h2 := (h 2 ⊥ Finset.univ (by norm_num) isMaximum_two ε h0 h1).1
  have h3 : τ 2 = 1 / 3 := by
    rw [heven 2 even_two]
    norm_num
  rwa [Finset.card_univ, Fintype.card_fin, h3] at h2

/-- The ground truth is a second-order critical point that is not spurious. -/
theorem not_spurious_truth {n : ℕ} (S : Finset (Fin n)) : ¬ Spurious S (truth S) := by
  rintro ⟨i, j, h⟩
  exact h rfl

/-- The hypotheses on the instances are satisfiable. -/
theorem instances_nonempty : ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (_ : 0 < n)
    (_ : G.IsMaximumIndepSet S) (ε : ℝ) (_ : 0 ≤ ε) (_ : ε ≤ 1), True :=
  ⟨2, ⊥, Finset.univ, by norm_num, isMaximum_two, 0, le_rfl, zero_le_one, trivial⟩

/-- The statement is an existence statement; the hypotheses on the instances are treated in
`instances_nonempty`. -/
theorem main_witness : True := trivial

/-- The hypotheses of the second statement are satisfiable. -/
theorem mainComplexity_witness : ∃ (ε : ℝ) (_ : 0 ≤ ε) (_ : ε ≤ 1), True :=
  ⟨0, le_rfl, zero_le_one, trivial⟩

end CompletionThreshold
