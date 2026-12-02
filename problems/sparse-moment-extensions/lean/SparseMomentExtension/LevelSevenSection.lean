import SparseMomentExtension.GramSection
import SparseMomentExtension.LevelSevenProjective

/-!
# The exact retained section at level seven for ternary octics
-/

open MvPolynomial Set
open scoped BigOperators

namespace SparseMomentExtension.LevelSeven

/-- The first ten quartic indices are exactly the inl summand of the existing index. -/
def retained : Finset Index := Finset.univ.filter fun i => i.isLeft

/-- The actual ordered quartic monomials of the existing moment functional. -/
noncomputable def quarticMonomial (i : Index) : Form := basisMonomial (quarticExponent i)

theorem eval_quarticMonomial (x : Point) (i : Index) :
    eval x (quarticMonomial i) = quartic x i := by
  simp only [quarticMonomial, basisMonomial, powers, quartic, atPoint, monomial,
    eval_ternary_exponent]

theorem gramLinear_eq_gram (A : Index → Index → ℝ) : gramLinear quarticMonomial A = gram A := by
  unfold gramLinear gram
  change (∑ i, ∑ j, A i j • (quarticMonomial i * quarticMonomial j)) = _
  simp [quarticMonomial, basisMonomial, monomial_mul, powers_add]

theorem projectiveRawLift_eq_rawPrefix :
    projectiveRawLift quarticMonomial retained = rawPrefix := by
  ext p
  constructor
  · rintro ⟨x, c, hc, hp⟩
    exact ⟨x, c, hc, fun i => by
      simpa only [eval_quarticMonomial] using hp (.inl i) (by simp [retained])⟩
  · rintro ⟨x, c, hc, hp⟩
    refine ⟨x, c, hc, fun i hi => ?_⟩
    rw [eval_quarticMonomial]
    cases i with
    | inl i => exact hp i
    | inr i => simp [retained] at hi

/-- Agreement of the projected nonnegative cone and the actual projective Gram cone on
the retained octic product span. -/
theorem exact_levelSeven_section :
    gramCone quarticMonomial (realProjectiveCone (generators ℂ)) ∩
        (retainedSpan quarticMonomial retained : Set Form) =
      nonnegativeHomogeneousForm (Fin 3) 8 ∩
        (retainedSpan quarticMonomial retained : Set Form) := by
  rw [← nonnegative_inter_retained_eq_homogeneous quarticMonomial retained 4 (fun i hi => ?_)]
  · apply gram_section_eq_of_projective_density
    rw [projectiveRawLift_eq_rawPrefix]
    exact realProjectiveCone_eq_closure
  · unfold quarticMonomial basisMonomial
    apply isHomogeneous_monomial
    cases i with
    | inr i => simp [retained] at hi
    | inl i =>
      simp only [powers, quarticExponent, Sum.elim_inl, ternary_exponent_degree,
        cubicExponent_coordinates]
      fin_cases i <;> decide

/-- The existing octic moment certificate is positive on the literal projective Gram cone. -/
theorem certificate_on_projectiveGramCone {f : Form}
    (hf : f ∈ gramCone quarticMonomial (realProjectiveCone (generators ℂ))) :
    0 ≤ functional f := by
  apply functional_nonneg
  obtain ⟨A, _, hgram, hpos⟩ := hf
  refine ⟨A, gramLinear_eq_gram A ▸ hgram, fun p hp => ?_⟩
  exact hpos p (algebraicPrefix_eq_realProjectiveCone ▸ hp)

end SparseMomentExtension.LevelSeven
