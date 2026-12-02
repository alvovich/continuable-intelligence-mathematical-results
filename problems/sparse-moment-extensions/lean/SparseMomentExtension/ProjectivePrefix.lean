import ToricDualSextics.Gram
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Real representatives of projective prefix varieties
-/

open MvPolynomial Set

namespace SparseMomentExtension

/-- The affine cone of the projective Zariski closure, evaluated on real representatives.
The homogeneous vanishing equations are taken on the complex generating set. The origin
is allowed as a representative of the affine cone. -/
def realProjectiveCone {ι : Type*} (generators : Set (ι → ℂ)) : Set (ι → ℝ) :=
  { p | ∀ (f : MvPolynomial ι ℂ) (d : ℕ), f.IsHomogeneous d →
    (∀ v ∈ generators, eval v f = 0) → eval (fun i ↦ (p i : ℂ)) f = 0 }

theorem realProjectiveCone_isClosed {ι : Type*} (generators : Set (ι → ℂ)) :
    IsClosed (realProjectiveCone generators) := by
  unfold realProjectiveCone
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro f
  apply isClosed_iInter
  intro d
  apply isClosed_iInter
  intro _homogeneous
  apply isClosed_iInter
  intro _vanishes
  exact isClosed_eq ((continuous_eval f).comp
    (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)))
    continuous_const

/-- Polynomial continuity gives one inclusion for every complex generating family. -/
theorem real_closure_subset_realProjectiveCone {ι : Type*}
    {realGenerators : Set (ι → ℝ)} {complexGenerators : Set (ι → ℂ)}
    (h : Set.MapsTo (fun (p : ι → ℝ) i ↦ (p i : ℂ)) realGenerators complexGenerators) :
    closure realGenerators ⊆ realProjectiveCone complexGenerators :=
  closure_minimal (fun _ hp _ _ _ hz ↦ hz _ (h hp)) (realProjectiveCone_isClosed _)

/-- Homogeneous equality on the generators extends to their projective closure. -/
theorem eval_eq_of_homogeneous_equality {ι : Type*} {generators : Set (ι → ℂ)}
    {p : ι → ℝ} (hp : p ∈ realProjectiveCone generators)
    {f g : MvPolynomial ι ℂ} {d : ℕ} (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (hfg : ∀ v ∈ generators, eval v f = eval v g) :
    eval (fun i ↦ (p i : ℂ)) f = eval (fun i ↦ (p i : ℂ)) g := by
  have hz := hp (f - g) d (hf.sub hg) (fun v hv => by simp [hfg v hv])
  simpa [sub_eq_zero] using hz

theorem eval_ternary_exponent {K : Type*} [CommRing K] (x : Fin 3 → K) (a b c : ℕ) :
    eval x (monomial (ToricDualSextics.exponent a b c) 1) = x 0 ^ a * x 1 ^ b * x 2 ^ c := by
  unfold ToricDualSextics.exponent
  rw [show monomial (Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b +
      Finsupp.single 2 c) (1 : K) =
      monomial (Finsupp.single 0 a) 1 * monomial (Finsupp.single 1 b) 1 *
        monomial (Finsupp.single 2 c) 1 by simp [monomial_mul]]
  simp [← X_pow_eq_monomial]

/-- The total degree of a ternary exponent tuple. -/
theorem ternary_exponent_degree (a b c : ℕ) :
    (ToricDualSextics.exponent a b c).degree = a + b + c := by
  simp [ToricDualSextics.exponent, map_add, Finsupp.degree_single]

namespace LevelFour

abbrev Coords (K : Type*) := ToricDualSextics.Coords K

/-- Projective representatives for the retained seven ternary cubic coordinates. -/
def realProjectiveLocus : Set (Coords ℝ) :=
  realProjectiveCone (ToricDualSextics.RawPrefix : Set (Coords ℂ))

private theorem mem_equations {p : Coords ℝ} (hp : p ∈ realProjectiveLocus) :
    ToricDualSextics.Equations p := by
  let Xc : Fin 10 → MvPolynomial (Fin 10) ℂ := X
  have hXc (i : Fin 10) : (Xc i).IsHomogeneous 1 := isHomogeneous_X ℂ i
  have hcone : p ∈ realProjectiveCone (ToricDualSextics.RawPrefix : Set (Coords ℂ)) := hp
  have elim {f g : MvPolynomial (Fin 10) ℂ} {d : ℕ} (hf : f.IsHomogeneous d)
      (hg : g.IsHomogeneous d)
      (hfg : ∀ v ∈ (ToricDualSextics.RawPrefix : Set (Coords ℂ)), eval v f = eval v g) :
      eval (fun i ↦ (p i : ℂ)) f = eval (fun i ↦ (p i : ℂ)) g :=
    eval_eq_of_homogeneous_equality hcone hf hg hfg
  have a := elim ((hXc 0).mul (hXc 3)) ((hXc 1).pow 2)
    (fun v hv => by simpa [Xc] using (ToricDualSextics.raw_equations hv).1)
  have b := elim ((hXc 0).mul (hXc 4)) ((hXc 1).mul (hXc 2))
    (fun v hv => by simpa [Xc] using (ToricDualSextics.raw_equations hv).2.1)
  have c := elim ((hXc 0).mul (hXc 5)) ((hXc 2).pow 2)
    (fun v hv => by simpa [Xc] using (ToricDualSextics.raw_equations hv).2.2.1)
  have d := elim (((hXc 0).pow 2).mul (hXc 6)) ((hXc 1).pow 3)
    (fun v hv => by simpa [Xc] using (ToricDualSextics.raw_equations hv).2.2.2.1)
  have e := elim ((hXc 0).mul ((hXc 6).pow 2)) ((hXc 3).pow 3)
    (fun v hv => by simpa [Xc] using (ToricDualSextics.raw_equations hv).2.2.2.2.1)
  have f := elim ((hXc 3).mul (hXc 5)) ((hXc 4).pow 2)
    (fun v hv => by simpa [Xc] using (ToricDualSextics.raw_equations hv).2.2.2.2.2)
  simp only [Xc, eval_mul, map_pow, eval_X, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    Complex.ofReal_inj] at a b c d e f
  exact ⟨a, b, c, d, e, f⟩

/-- The exact real projective locus of the level-four ternary cubic prefix, including its
origin in the affine cone, is the Euclidean closure of the actual real prefix vectors. -/
theorem realProjectiveLocus_eq_closure :
    realProjectiveLocus = closure (ToricDualSextics.RawPrefix : Set (Coords ℝ)) := by
  refine le_antisymm (fun p hp => (ToricDualSextics.real_locus p).mpr (mem_equations hp)) ?_
  apply real_closure_subset_realProjectiveCone
  intro _ hp
  obtain ⟨x, y, z, s, t, u, rfl⟩ := hp
  refine ⟨(x : ℂ), (y : ℂ), (z : ℂ), (s : ℂ), (t : ℂ), (u : ℂ), ?_⟩
  ext i
  fin_cases i <;> simp [ToricDualSextics.prefixVector]

end LevelFour
end SparseMomentExtension
