import RealAlgebraicQE.Formula

/-! # Exact semialgebraic projection over the original coefficient ring

Semialgebraic means a finite Boolean combination of polynomial comparisons, with no
quantifiers. The projection theorem applies uniformly at every real parameter value.
Finite sign predicates are included literally, not just through quantified definability.
-/

namespace RealAlgebraicQE

noncomputable section
open Set

variable (K : Type*) [CommRing K] [Algebra K ℝ]

/-- A set presented by an actual quantifier-free polynomial formula over `K`. -/
def IsSemialgebraicOver {n : ℕ} (s : Set (Fin n → ℝ)) : Prop :=
  ∃ p : PolynomialFormula K n, ∀ x, p.Holds x ↔ x ∈ s

namespace IsSemialgebraicOver

variable {K} {n : ℕ} {s t : Set (Fin n → ℝ)}

theorem univ : IsSemialgebraicOver K (Set.univ : Set (Fin n → ℝ)) :=
  ⟨.imp .fals .fals, fun _ => by simp [PolynomialFormula.Holds]⟩

theorem empty : IsSemialgebraicOver K (∅ : Set (Fin n → ℝ)) :=
  ⟨.fals, fun _ => Iff.rfl⟩

theorem compl (hs : IsSemialgebraicOver K s) : IsSemialgebraicOver K sᶜ := by
  obtain ⟨p, hp⟩ := hs
  exact ⟨.imp p .fals, fun x => by simpa [PolynomialFormula.Holds] using not_congr (hp x)⟩

theorem union (hs : IsSemialgebraicOver K s) (ht : IsSemialgebraicOver K t) :
    IsSemialgebraicOver K (s ∪ t) := by
  classical
  obtain ⟨p, hp⟩ := hs
  obtain ⟨q, hq⟩ := ht
  refine ⟨.imp (.imp p .fals) q, fun x => ?_⟩
  change ((p.Holds x → False) → q.Holds x) ↔ _
  rw [hp, hq]
  change ((x ∈ s → False) → x ∈ t) ↔ x ∈ s ∨ x ∈ t
  tauto

theorem inter (hs : IsSemialgebraicOver K s) (ht : IsSemialgebraicOver K t) :
    IsSemialgebraicOver K (s ∩ t) := by
  simpa only [compl_union, compl_compl] using (hs.compl.union ht.compl).compl

theorem iUnion {ι : Type*} [Finite ι] (s : ι → Set (Fin n → ℝ))
    (hs : ∀ i, IsSemialgebraicOver K (s i)) : IsSemialgebraicOver K (⋃ i, s i) := by
  classical
  let := Fintype.ofFinite ι
  have hf (a : Finset ι) : IsSemialgebraicOver K (⋃ i ∈ a, s i) := by
    induction a using Finset.induction with
    | empty => simpa using (empty (K := K) (n := n))
    | insert i a _ ih =>
      simpa only [Finset.mem_insert, iUnion_iUnion_eq_or_left] using (hs i).union ih
  simpa using hf Finset.univ

theorem iInter {ι : Type*} [Finite ι] (s : ι → Set (Fin n → ℝ))
    (hs : ∀ i, IsSemialgebraicOver K (s i)) : IsSemialgebraicOver K (⋂ i, s i) := by
  simpa using (iUnion (fun i => (s i)ᶜ) (fun i => (hs i).compl)).compl

theorem polynomial_lt (p : MvPolynomial (Fin n) K) :
    IsSemialgebraicOver K {x | p.eval₂ (algebraMap K ℝ) x < 0} :=
  ⟨.lt p, fun _ => Iff.rfl⟩

theorem polynomial_eq (p : MvPolynomial (Fin n) K) :
    IsSemialgebraicOver K {x | p.eval₂ (algebraMap K ℝ) x = 0} :=
  ⟨.eq p, fun _ => Iff.rfl⟩

theorem polynomial_sign (p : MvPolynomial (Fin n) K) (a : SignType) :
    IsSemialgebraicOver K {x | SignType.sign (p.eval₂ (algebraMap K ℝ) x) = a} := by
  cases a with
  | zero => simpa using polynomial_eq p
  | neg =>
    change IsSemialgebraicOver K {x | SignType.sign (p.eval₂ (algebraMap K ℝ) x) = -1}
    simpa only [sign_eq_neg_one_iff] using polynomial_lt p
  | pos =>
    change IsSemialgebraicOver K {x | SignType.sign (p.eval₂ (algebraMap K ℝ) x) = 1}
    simpa only [MvPolynomial.eval₂_neg, neg_lt_zero, sign_eq_one_iff] using polynomial_lt (-p)

/-- The full one-variable Tarski projection theorem; the coefficient ring is unchanged. -/
theorem projection {s : Set (Fin (n + 1) → ℝ)} (hs : IsSemialgebraicOver K s) :
    IsSemialgebraicOver K {x | ∃ y : ℝ, Fin.cons y x ∈ s} := by
  obtain ⟨p, hp⟩ := hs
  obtain ⟨q, hq⟩ := p.exists_projection
  exact ⟨q, fun x => (hq x).trans (exists_congr fun y => hp (Fin.cons y x))⟩

/-- All finite Boolean sign predicates are semialgebraic over the same coefficients. -/
theorem sign_predicate {ι : Type*} [Finite ι]
    (p : ι → MvPolynomial (Fin n) K) (B : (ι → SignType) → Prop) :
    IsSemialgebraicOver K {x | B (fun i => SignType.sign ((p i).eval₂ (algebraMap K ℝ) x))} := by
  classical
  let s (v : {v : ι → SignType // B v}) : Set (Fin n → ℝ) :=
    ⋂ i, {x | SignType.sign ((p i).eval₂ (algebraMap K ℝ) x) = v.val i}
  have hs : ∀ v, IsSemialgebraicOver K (s v) := fun v =>
    iInter _ (fun i => polynomial_sign (p i) (v.val i))
  have he : (⋃ v, s v) =
      {x | B (fun i => SignType.sign ((p i).eval₂ (algebraMap K ℝ) x))} := by
    ext x
    simp only [s, mem_iUnion, mem_iInter, mem_ofPred_eq, Subtype.exists]
    constructor
    · rintro ⟨v, hv, he⟩
      exact (funext he) ▸ hv
    · intro hx
      exact ⟨_, hx, fun _ => rfl⟩
  rw [← he]
  exact iUnion s hs

/-- The source's precise finite-sign projection endpoint, with arbitrary parameters and degrees. -/
theorem exists_sign_projection {ι : Type*} [Finite ι]
    (p : ι → MvPolynomial (Fin (n + 1)) K) (B : (ι → SignType) → Prop) :
    ∃ q : PolynomialFormula K n, ∀ x,
      q.Holds x ↔ ∃ y : ℝ,
        B (fun i => SignType.sign ((p i).eval₂ (algebraMap K ℝ) (Fin.cons y x))) :=
  (sign_predicate p B).projection

/-- Any finite first-order formula has a quantifier-free semialgebraic satisfaction set. -/
theorem of_formula (p : QuantifiedFormula K n) :
    IsSemialgebraicOver K {x | p.Holds x} := p.exists_quantifier_free

end IsSemialgebraicOver

end
end RealAlgebraicQE
