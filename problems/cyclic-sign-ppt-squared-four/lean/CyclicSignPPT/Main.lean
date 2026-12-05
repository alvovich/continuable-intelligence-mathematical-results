import CyclicSignPPT.Structure

/-! # The main theorem -/

set_option autoImplicit false

namespace CyclicSignPPT

open scoped ComplexConjugate

/-- The composition of two PPT maps with cyclic sign covariance is entanglement breaking. -/
theorem main : Statement := by
  intro Φ Ψ h h' hP hP'
  obtain ⟨a0, a1, a2, a3, b1, b2, c1, c2, r, ha, ⟨hb1, hb2, hb3⟩, hc1, hc2, hc3⟩ := ppt_row h hP
  obtain ⟨a0', a1', a2', a3', b1', b2', c1', c2', r', ha', ⟨hb1', hb2', hb3'⟩, hc1', hc2', hc3'⟩ :=
    ppt_row h' hP'
  refine Sep.breaking ?_
  rw [choi_eq (covariant_comp h h')]
  have s := core r r'
  have n1 : (-1 : ZMod 4) = 3 := rfl
  have n2 : (-2 : ZMod 4) = 2 := rfl
  have n3 : (-3 : ZMod 4) = 1 := rfl
  have z1 : (1 : ZMod 4) ≠ 0 := by decide
  have z2 : (2 : ZMod 4) ≠ 0 := by decide
  have z3 : (3 : ZMod 4) ≠ 0 := by decide
  have hA : ∀ m, rowA (Φ ∘ₗ Ψ) m = four ((a0' * a0 + a1' * a3 + a2' * a2 + a3' * a1 : ℝ) : ℂ)
      ((a0' * a1 + a1' * a0 + a2' * a3 + a3' * a2 : ℝ) : ℂ)
      ((a0' * a2 + a1' * a1 + a2' * a0 + a3' * a3 : ℝ) : ℂ)
      ((a0' * a3 + a1' * a2 + a2' * a1 + a3' * a0 : ℝ) : ℂ) m := by
    refine forall_four ?_ ?_ ?_ ?_ <;> rw [rowA_comp h h', sum_four, ha, ha'] <;> push_cast <;> rfl
  have hB : ∀ m, m ≠ 0 → rowB (Φ ∘ₗ Ψ) m = four 0 (b1 * b1' + conj c1 * c1')
      ((b2 * b2' + c2 * c2' : ℝ) : ℂ) (star (b1 * b1' + conj c1 * c1')) m := by
    refine forall_four (fun e => absurd rfl e) (fun _ => ?_) (fun _ => ?_) (fun _ => ?_)
    · rw [rowB_comp h h' z1, n1, hb1, hb1', hc1', hc3, four_one, Complex.star_def]
      ring
    · rw [rowB_comp h h' z2, n2, hb2, hb2', hc2', hc2, four_two]
      push_cast
      ring
    · rw [rowB_comp h h' z3, n3, hb3, hb3', hc3', hc1, four_three]
      simp only [Complex.star_def, map_add, map_mul, Complex.conj_conj]
      ring
  have hC : ∀ m, m ≠ 0 → rowC (Φ ∘ₗ Ψ) m = four 0 (c1 * b1' + conj b1 * c1')
      ((c2 * b2' + b2 * c2' : ℝ) : ℂ) (star (c1 * b1' + conj b1 * c1')) m := by
    refine forall_four (fun e => absurd rfl e) (fun _ => ?_) (fun _ => ?_) (fun _ => ?_)
    · rw [rowC_comp h h' z1, n1, hc1, hb1', hc1', hb3, four_one, Complex.star_def]
      ring
    · rw [rowC_comp h h' z2, n2, hc2, hb2', hc2', hb2, four_two]
      push_cast
      ring
    · rw [rowC_comp h h' z3, n3, hc3, hb3', hc3', hb1, four_three]
      simp only [Complex.star_def, map_add, map_mul, Complex.conj_conj]
      ring
  rw [tri_congr hA hB hC]
  exact s

end CyclicSignPPT
