import SparseMomentExtension.LexSplit
import SparseMomentExtension.SplitFaceDensity
import SparseMomentExtension.GramSection

/-!
# Literal real projective density and the retained homogeneous Gram section
-/

open MvPolynomial Set
open scoped BigOperators

namespace SparseMomentExtension

variable {κ τ : Type*} [Fintype κ] [LinearOrder κ]

omit [LinearOrder κ] [Fintype κ] in
private theorem rowSynthesis_range_reindex {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (e : ι ≃ ρ) (row : ρ → κ → ℤ) :
    (rowSynthesis (row ∘ e)).range = (rowSynthesis row).range := by
  ext v
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c ∘ e.symm, ?_⟩
    simp only [rowSynthesis_eq_sum]
    symm
    exact Fintype.sum_equiv e _ _ (by simp)
  · rintro ⟨c, rfl⟩
    refine ⟨c ∘ e, ?_⟩
    simp only [rowSynthesis_eq_sum]
    exact e.sum_comp (fun i : ρ ↦ c i • row i)

/-- The exponent assignments to the retained monomial coordinates are precisely the
fixed-degree lexicographic prefix through the cutoff. -/
def lexExponents (a : κ → ℕ) : PrefixExponent a → κ → ℕ := Subtype.val

/-- For every positive degree and cutoff, the real locus cut out by the entire homogeneous
complex projective ideal is exactly the closure of real projective generator vectors.
Tail coordinates are free and no reality or irreducibility assumption on a chart is used. -/
theorem lex_realProjectiveCone_eq_closure (a : κ → ℕ) (hdegree : 0 < ∑ j, a j) :
    realProjectiveCone (projectiveGenerators (τ := τ) (lexExponents a)) =
      closure (projectiveGenerators (lexExponents a)) := by
  classical
  let _ : Fintype (PrefixExponent a) := Fintype.ofFinite _
  apply realProjectiveCone_eq_closure_of_splitExposed (lexExponents a) (∑ j, a j) hdegree
    (fun i ↦ prefix_degree i.property)
  intro w b hbound
  let W (j : κ) : ℤ := w j
  have hwCast (x : κ → ℕ) :
      exponentScore W x = ((∑ j, w j * x j : ℕ) : ℤ) := by
    simp [exponentScore, W]
  have hglobal (x : κ → ℕ) (hx : IsLexPrefix a x) : exponentScore W x ≤ (b : ℤ) := by
    rw [hwCast]
    exact_mod_cast hbound ⟨x, hx⟩
  let S := {i : PrefixExponent a // (∑ j, w j * lexExponents a i j) = b}
  let S' := ExposedPrefix a W b
  let _ : Fintype S' := Fintype.ofFinite _
  let e : S ≃ S' :=
    { toFun := fun i ↦ ⟨i.val, by
        rw [hwCast]
        exact_mod_cast i.property⟩
      invFun := fun i ↦ ⟨i.val, by
        have hi := i.property
        rw [hwCast] at hi
        exact_mod_cast hi⟩
      left_inv := fun i ↦ Subtype.ext rfl
      right_inv := fun i ↦ Subtype.ext rfl }
  obtain ⟨Q, hQ⟩ := exposed_homogenized_lattice_split hglobal
  let row := homogenizedExponent (fun i : S' ↦ i.val.val)
  refine ⟨Q, ?_⟩
  change IsCompl (rowSynthesis (row ∘ e)).range Q
  rw [rowSynthesis_range_reindex e row]
  exact hQ

/-- The exponents of the omitted degree-d monomials, where d is the cutoff degree. -/
def TailExponent (a : κ → ℕ) :=
  {x : κ → ℕ // (∑ j, x j) = ∑ j, a j ∧ ¬IsLexPrefix a x}

instance (a : κ → ℕ) : Finite (TailExponent a) := by
  classical
  let f (x : TailExponent a) (j : κ) : Fin ((∑ i, a i) + 1) := ⟨x.val j, by
    have hl : x.val j ≤ ∑ i, x.val i :=
      Finset.single_le_sum (fun i _ ↦ Nat.zero_le (x.val i)) (Finset.mem_univ j)
    rw [x.property.1] at hl
    exact Nat.lt_succ_of_le hl⟩
  exact Finite.of_injective f (fun x y h ↦ Subtype.ext (funext fun j ↦
    congrArg Fin.val (congrFun h j)))

/-- The complete monomial column indexed by the disjoint retained and omitted portions. -/
abbrev LexMonomialIndex (a : κ → ℕ) := PrefixExponent a ⊕ TailExponent a

/-- The exponent of a column coordinate. -/
def lexColumnExponent (a : κ → ℕ) (i : LexMonomialIndex a) : κ → ℕ :=
  i.elim Subtype.val Subtype.val

/-- The degree-d monomial of a full column coordinate. -/
noncomputable def lexMonomial (a : κ → ℕ) (i : LexMonomialIndex a) :
    MvPolynomial κ ℝ :=
  monomial (Finsupp.equivFunOnFinite.symm (lexColumnExponent a i)) 1

/-- The retained subset of the full monomial column. -/
noncomputable def lexRetained (a : κ → ℕ) [Fintype (LexMonomialIndex a)] :
    Finset (LexMonomialIndex a) := by
  classical
  exact Finset.univ.filter (fun i ↦ ∃ j, i = Sum.inl j)

theorem lexMonomial_homogeneous (a : κ → ℕ) (i : LexMonomialIndex a) :
    (lexMonomial a i).IsHomogeneous (∑ j, a j) := by
  apply isHomogeneous_monomial
  rw [Finsupp.degree_eq_sum]
  have hc : (Finsupp.equivFunOnFinite.symm (lexColumnExponent a i) : κ → ℕ) =
      lexColumnExponent a i := Finsupp.equivFunOnFinite.apply_symm_apply _
  change (∑ j, (Finsupp.equivFunOnFinite.symm (lexColumnExponent a i) : κ → ℕ) j) =
    ∑ j, a j
  rw [hc]
  cases i with
  | inl i => exact prefix_degree i.property
  | inr i => exact i.property.1

theorem lexMonomial_eval (a : κ → ℕ) (i : LexMonomialIndex a) (x : κ → ℝ) :
    eval x (lexMonomial a i) = ∏ j, x j ^ lexColumnExponent a i j := by
  rw [lexMonomial, eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  exact congrArg (fun α : κ → ℕ ↦ ∏ j, x j ^ α j)
    (Finsupp.equivFunOnFinite.apply_symm_apply (lexColumnExponent a i))

theorem lex_projectiveRawLift_eq (a : κ → ℕ) [Fintype (LexMonomialIndex a)] :
    projectiveGenerators (lexExponents a) = projectiveRawLift (lexMonomial a) (lexRetained a) := by
  ext p
  constructor
  · rintro ⟨x, c, hc, hx⟩
    refine ⟨x, c, hc, ?_⟩
    intro i hi
    have he : ∃ j, i = Sum.inl j := by simpa [lexRetained] using hi
    obtain ⟨j, rfl⟩ := he
    rw [lexMonomial_eval]
    exact hx j
  · rintro ⟨x, c, hc, hx⟩
    refine ⟨x, c, hc, fun i ↦ ?_⟩
    rw [hx (Sum.inl i) (by simp [lexRetained]), lexMonomial_eval]
    rfl

/-- The exact analytic section identity, for every positive degree and cutoff. -/
theorem lex_exact_projective_section (a : κ → ℕ) [Fintype (LexMonomialIndex a)]
    (hdegree : 0 < ∑ j, a j) :
    gramCone (lexMonomial a) (realProjectiveCone (projectiveGenerators (lexExponents a))) ∩
        (retainedSpan (lexMonomial a) (lexRetained a) : Set (MvPolynomial κ ℝ)) =
      nonnegativeHomogeneousForm κ ((∑ j, a j) + ∑ j, a j) ∩
        (retainedSpan (lexMonomial a) (lexRetained a) : Set (MvPolynomial κ ℝ)) := by
  rw [← nonnegative_inter_retained_eq_homogeneous _ _ _ (fun i _ ↦ lexMonomial_homogeneous a i)]
  apply gram_section_eq_of_projective_density
  rw [lex_realProjectiveCone_eq_closure a hdegree, lex_projectiveRawLift_eq]

end SparseMomentExtension
