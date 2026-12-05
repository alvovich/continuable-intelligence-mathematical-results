import SSMComposition.Diagonal
import SSMComposition.RandomStatement

set_option autoImplicit false

/-!
# The hypotheses of the randomised statement are satisfiable
-/

namespace SSMComposition

open MeasureTheory

/-- A deterministic SSM solving a task is a randomised one, with every probability at most one. -/
theorem Solves.withProbability {L d m : ℕ} {S : SSM L d m} {T : Task} (h : Solves S T) {Ω : Type}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {δ : ℝ} (hδ : δ ≤ 1) :
    SolvesWithProbability μ (fun _ => S) T δ := by
  obtain ⟨dec, hdec⟩ := h
  refine ⟨fun _ => dec, fun I => ?_⟩
  simp only [hdec I, Set.ofPred_true, MeasurableSet.univ, probReal_univ, true_and, hδ]

theorem randomized_witness : ∃ (K L N d m p : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (_ : IsProbabilityMeasure μ) (S : Ω → SSM L d m) (_ : 1 ≤ L) (_ : L ≤ K)
    (_ : ∀ ω, HasPrecision (S ω) (composition N K) p),
    (∃ (_ : SolvesWithProbability μ S (composition N K) (2 / 3)), True) ∧
    (∃ (_ : SolvesWithProbability μ S (composition N K) (2 / 3)) (_ : ∀ ω, (S ω).IsDiagonal),
      True) ∧
    ∃ (δ : ℝ) (_ : SolvesWithProbability μ S (composition N K) δ), True := by
  obtain ⟨m, S, h0, h1, h2⟩ := diagonal_upper 2 3 (by omega) (by omega)
  have h3 : SolvesWithProbability (Measure.dirac true) (fun _ => S) (composition 3 2) (2 / 3) :=
    h1.withProbability _ (by norm_num)
  exact ⟨2, 2, 3, 3, m, _, Bool, inferInstance, Measure.dirac true, inferInstance, fun _ => S,
    by omega, le_rfl, fun _ => h2.hasPrecision, ⟨h3, trivial⟩, ⟨h3, fun _ => h0, trivial⟩, 2 / 3,
    h3, trivial⟩

end SSMComposition
