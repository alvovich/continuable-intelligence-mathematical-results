import SparseMomentExtension.RationalExposure
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Reduction of real projective density to exposed integral row lattices
-/

open MvPolynomial Set

namespace SparseMomentExtension

variable {ι κ τ : Type*} [Fintype κ]

/-- Forgetting some retained coordinates commutes with their homogeneous vanishing conditions. -/
theorem reindex_realProjectiveCone {ρ : Type*}
    (a : ι → κ → ℕ) (reindex : ρ → ι) {p : (ι ⊕ τ) → ℝ}
    (hp : p ∈ realProjectiveCone (projectiveGenerators a)) :
    p ∘ Sum.map reindex id ∈ realProjectiveCone (projectiveGenerators (a ∘ reindex)) := by
  intro f d hf hvan
  let r : ρ ⊕ τ → ι ⊕ τ := Sum.map reindex id
  have h := hp (rename r f) d hf.rename_isHomogeneous (fun v hv => by
    rw [eval_rename]
    obtain ⟨x, c, hc, hv⟩ := hv
    exact hvan (v ∘ r) ⟨x, c, hc, fun i ↦ hv (reindex i)⟩)
  simpa only [eval_rename, Function.comp_def, r] using h

/-- The real generators map into the complex generators by the coefficient inclusion. -/
theorem ofReal_projectiveGenerators (a : ι → κ → ℕ) :
    Set.MapsTo (fun (p : (ι ⊕ τ) → ℝ) i ↦ (p i : ℂ))
      (projectiveGenerators a) (projectiveGenerators a) := by
  rintro p ⟨x, c, hc, hp⟩
  refine ⟨fun j ↦ (x j : ℂ), (c : ℂ), Complex.ofReal_ne_zero.mpr hc, fun i => ?_⟩
  simpa [evalPowers, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow] using
    congrArg Complex.ofReal (hp i)

variable [Fintype ι]

/-- For a homogeneous monomial family, real projective density follows once the
homogenized lattice of each exposed face has an integral complement. This theorem identifies
the remaining lattice claim for a lexicographic prefix. -/
theorem realProjectiveCone_eq_closure_of_splitExposed
    (a : ι → κ → ℕ) (degree : ℕ) (hdegree : 0 < degree)
    (hhomogeneous : ∀ i, (∑ j, a i j) = degree)
    (hsplit : ∀ (w : κ → ℕ) (b : ℕ), (∀ i, (∑ j, w j * a i j) ≤ b) →
      ∃ Q : Submodule ℤ (Option κ → ℤ),
        IsCompl (rowSynthesis
          (homogenizedExponent (fun i : {i : ι // (∑ j, w j * a i j) = b} ↦ a i))).range Q) :
    realProjectiveCone (projectiveGenerators (τ := τ) a) = closure (projectiveGenerators a) := by
  classical
  refine le_antisymm ?_ (real_closure_subset_realProjectiveCone (ofReal_projectiveGenerators a))
  intro p hp
  by_cases hsupport : ∃ i, p (.inl i) ≠ 0
  · obtain ⟨w, b, heq, hlt⟩ :=
      natural_exposingWeight_of_projectiveCone a p degree hhomogeneous hp hsupport
    have hbound (i : ι) : (∑ j, w j * a i j) ≤ b := by
      by_cases hi : p (.inl i) = 0
      · exact (hlt i hi).le
      · exact (heq i hi).le
    obtain ⟨Q, hQ⟩ := hsplit w b hbound
    let S := {i : ι // (∑ j, w j * a i j) = b}
    let pa : S ⊕ τ → ℝ := p ∘ Sum.map Subtype.val id
    let exponents : S → κ → ℕ := a ∘ Subtype.val
    have hpa : pa ∈ realProjectiveCone (projectiveGenerators exponents) :=
      reindex_realProjectiveCone a Subtype.val hp
    have hn (i : S) : pa (.inl i) ≠ 0 := by
      intro hi
      have hm := hlt i.val hi
      exact (ne_of_lt hm) i.property
    let pu (i : S) : ℝˣ := Units.mk0 (pa (.inl i)) (hn i)
    obtain ⟨c, r, hr⟩ := nonzero_parameters_of_binomial_and_split exponents pu Q hQ
      (fun u v hu hv => binomial_relation_on_realProjectiveCone exponents hpa u v hu hv)
    refine mem_closure_projectiveGenerators_of_face_parameters a p w b
      (fun j ↦ (r j : ℝ)) c c.ne_zero hbound (fun i => ?_)
    by_cases hi : (∑ j, w j * a i j) = b
    · rw [if_pos hi]
      simpa [pu, pa, exponents, evalPowers, Units.val_pow_eq_pow_val] using
        congrArg (fun t : ℝˣ ↦ (t : ℝ)) (hr ⟨i, hi⟩)
    · rw [if_neg hi]
      by_contra hz
      exact hi (heq i hz)
  · push Not at hsupport
    refine subset_closure ⟨0, 1, one_ne_zero, fun i ↦ ?_⟩
    have hpos : ∃ j, a i j ≠ 0 := by
      by_contra! h
      exact hdegree.ne' (by simpa [h] using (hhomogeneous i).symm)
    obtain ⟨j, hj⟩ := hpos
    have hz : evalPowers a (0 : κ → ℝ) i = 0 := by
      unfold evalPowers
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj])
    rw [hsupport i, hz, mul_zero]

end SparseMomentExtension
