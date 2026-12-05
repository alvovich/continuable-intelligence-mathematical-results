import HarmonicCubicFour.Main

set_option autoImplicit false

/-!
# Sanity checks for the definitions
-/

namespace HarmonicCubicFour

open MvPolynomial

/-- The hypotheses of the statement are satisfiable. -/
theorem main_witness : (∃ (p : MvPolynomial (Fin 3) ℝ) (_ : p ≠ 0) (_ : IsHarmonicCubic p), True) ∧
    ∃ (p : MvPolynomial (Fin 4) ℝ) (_ : p ≠ 0) (_ : IsHarmonicCubic p), True :=
  ⟨⟨prodForm, prodForm_ne_zero, isHarmonicCubic_prodForm, trivial⟩,
    ⟨lawson, lawson_facts.2.1, lawson_facts.1, trivial⟩⟩

/-- The ratio of every nonzero harmonic cubic form on `ℝ⁴` is at least `32 / 9`. -/
theorem le_ratio {p : MvPolynomial (Fin 4) ℝ} (hp0 : p ≠ 0) (hp : IsHarmonicCubic p) :
    32 / 9 ≤ ratio p :=
  main.2.1.2 ⟨p, hp0, hp, rfl⟩

/-- The cube of a coordinate is not harmonic. -/
theorem not_isHarmonicCubic_cube : ¬ IsHarmonicCubic (X 0 ^ 3 : MvPolynomial (Fin 4) ℝ) := by
  intro h
  have e : (X 0 ^ 3 : MvPolynomial (Fin 4) ℝ) =
      quart ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    simp [quart]
  have h2 := h.2
  rw [e] at h2
  have h3 := (relations h2).1
  simp at h3

end HarmonicCubicFour
