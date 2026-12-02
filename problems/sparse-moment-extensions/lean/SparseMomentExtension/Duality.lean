import SparseMomentExtension.Certificate
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Gram duality for the explicit certificate

The functional is defined on the coefficient space and then evaluated
on each Gram presentation of an octic form.
-/

open scoped BigOperators
open Set

namespace SparseMomentExtension

abbrev Form := MvPolynomial (Fin 3) ℝ

noncomputable def powers (e : Exponents) : Fin 3 →₀ ℕ :=
  ToricDualSextics.exponent e.1 e.2.1 e.2.2

theorem powers_add (a b : Exponents) : powers (addExponents a b) = powers a + powers b := by
  unfold powers addExponents ToricDualSextics.exponent
  simp only [Finsupp.single_add]
  abel

theorem exponents_powers (e : Exponents) : exponents (powers e) = e := by
  simp [exponents, powers, ToricDualSextics.exponent, Fin.isValue]

/-- The coefficient functional determined by the full moment sequence. -/
noncomputable def functional : Form →ₗ[ℝ] ℝ :=
  ToricDualSextics.functional (fun p ↦ fullMoment (exponents p))

noncomputable def basisMonomial (e : Exponents) : Form := MvPolynomial.monomial (powers e) 1

theorem functional_monomial (e : Exponents) :
    functional (basisMonomial e) = fullMoment e := by
  unfold functional basisMonomial
  rw [ToricDualSextics.functional_monomial, one_mul, exponents_powers]

/-- A polynomial presentation by a matrix on the fifteen quartics. -/
noncomputable def gram (A : Index → Index → ℝ) : Form :=
  ∑ i, ∑ j, A i j • basisMonomial (addExponents (quarticExponent i) (quarticExponent j))

def quadratic (A : Index → Index → ℝ) (v : Index → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * (v i * v j)

theorem functional_gram (A : Index → Index → ℝ) :
    functional (gram A) =
      (∑ k, quadratic A (mixedAtom k)) + ∑ k, pivot k * quadratic A (tailAtom k) := by
  simp only [gram, map_sum, map_smul, functional_monomial, smul_eq_mul, ← certificate_entry,
    certificateMatrix, mul_add, Finset.sum_add_distrib, Finset.mul_sum, quadratic]
  congr 1
  · calc
      _ = ∑ i, ∑ k, ∑ j, A i j * (mixedAtom k i * mixedAtom k j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  · calc
      _ = ∑ i, ∑ k, ∑ j, A i j * (pivot k * (tailAtom k i * tailAtom k j)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = ∑ k, ∑ i, ∑ j, A i j * (pivot k * (tailAtom k i * tailAtom k j)) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring

/-- Real vectors in the common zero set of polynomial equations for the prefix. -/
def algebraicPrefix : Set (Index → ℝ) :=
  {v | ∀ f : MvPolynomial Index ℝ, (∀ w ∈ rawPrefix, MvPolynomial.eval w f = 0) →
    MvPolynomial.eval v f = 0}

theorem closure_subset_algebraicPrefix : closure rawPrefix ⊆ algebraicPrefix := by
  intro v hv f hf
  have hc : IsClosed {w : Index → ℝ | MvPolynomial.eval w f = 0} :=
    isClosed_eq (MvPolynomial.continuous_eval f) continuous_const
  exact (closure_minimal hf hc) hv

/-- The cone of forms with a Gram presentation nonnegative on the algebraic prefix. -/
def GramCone : Set Form :=
  {f | ∃ A : Index → Index → ℝ, gram A = f ∧ ∀ v ∈ algebraicPrefix, 0 ≤ quadratic A v}

theorem functional_nonneg {f : Form} (hf : f ∈ GramCone) : 0 ≤ functional f := by
  obtain ⟨A, rfl, hA⟩ := hf
  rw [functional_gram]
  exact add_nonneg
    (Finset.sum_nonneg fun k _ ↦
      hA _ (closure_subset_algebraicPrefix (joined_mem_closure _ _)))
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (pivot_positive k).le
      (hA _ (closure_subset_algebraicPrefix (tailOnly_mem_closure _))))

theorem functional_sparse (a b c : ℕ) :
    functional (basisMonomial (a + 2, b, c)) = datum a b c := by
  rw [functional_monomial]
  simp [fullMoment, show 2 ≤ a + 2 by omega]

theorem exact_sparse_gap :
    (∀ f ∈ GramCone, 0 ≤ functional f) ∧
      (∀ a b c : ℕ, functional (basisMonomial (a + 2, b, c)) = datum a b c) ∧
      ¬ ∃ μ : MeasureTheory.Measure Point, Represents μ :=
  ⟨fun _ ↦ functional_nonneg, functional_sparse, fun ⟨μ, hμ⟩ ↦ no_sparse_measure μ hμ⟩

end SparseMomentExtension
