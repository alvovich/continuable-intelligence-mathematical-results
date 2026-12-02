import WignerDilation.OperatorProofs.PencilNormalizedWord
import WignerDilation.OperatorProofs.FockStack

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

/-- Omitting identity positions commutes with ordered multiplication. -/
theorem prod_optional_word {I M : Type*} [Monoid M] (w : List (Option I)) (f : I → M) :
    (w.map fun x ↦ Option.elim x 1 f).prod = ((w.filterMap id).map f).prod := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [ih]

theorem normalizedGUEWord_filter_optional {d N p : ℕ}
    (g : Fin d × (Fin N × Fin N) → ℝ) (c : Fin p → Option (Fin d)) :
    let f (i : Fin d) := gueMatrix (fun q ↦ g (i,q))
    let w := (List.ofFn c).filterMap id
    (N : ℂ)⁻¹ * Matrix.trace (List.ofFn fun j ↦ Option.elim (c j) 1 f).prod =
      (N : ℂ)⁻¹ * Matrix.trace (w.map f).prod := by
  dsimp only
  rw [List.ofFn_comp' c (fun a ↦ a.elim 1 (fun i ↦ gueMatrix (fun q ↦ g (i, q)))),
    prod_optional_word]

theorem fockWord_filter_optional {d p : ℕ}
    (c : Fin p → Option (Fin d)) :
    let w := (List.ofFn c).filterMap id
    (List.ofFn fun j ↦ Option.elim (c j) 1 semicircular).prod =
      (w.map semicircular).prod := by
  dsimp only
  rw [List.ofFn_comp' c (fun a ↦ a.elim 1 semicircular), prod_optional_word]

end WignerDilation.OperatorProofs
