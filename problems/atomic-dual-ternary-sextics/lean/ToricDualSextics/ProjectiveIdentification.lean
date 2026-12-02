import SparseMomentExtension.ProjectivePrefix

/-! # The projective zero locus of the ternary sextic prefix -/

open Set Filter MvPolynomial
open scoped Topology

namespace ToricDualSextics

/-- Only nonzero members of this affine prefix family define projective points. -/
def complexNonzeroPrefix : Set (Coords ℂ) := RawPrefix \ {0}

/-- Representatives of the projective closure, with the affine origin adjoined.
The test family consists of all homogeneous polynomials, in each degree. -/
def complexProjectiveClosureCone : Set (Coords ℂ) :=
  {p | ∀ (f : MvPolynomial (Fin 10) ℂ) (d : ℕ), f.IsHomogeneous d →
    (∀ v ∈ complexNonzeroPrefix, eval v f = 0) → eval p f = 0 }

theorem closure_complexNonzeroPrefix :
    closure complexNonzeroPrefix = closure (RawPrefix : Set (Coords ℂ)) := by
  apply le_antisymm (closure_mono sdiff_subset)
  apply closure_minimal _ isClosed_closure
  intro p hp
  by_cases h0 : p = 0
  · subst p
    let g (t : ℂ) := prefixVector 0 0 0 t 0 0
    have hg : Continuous g := by
      apply continuous_pi
      intro i
      fin_cases i <;> first | exact continuous_const | exact continuous_id
    have h0 : g 0 = 0 := by
      ext i
      fin_cases i <;> simp [g, prefixVector]
    rw [← h0]
    have ht : Tendsto g (𝓝[≠] (0 : ℂ)) (𝓝 (g 0)) :=
      hg.continuousAt.continuousWithinAt
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ)] with a ha
    refine ⟨⟨0, 0, 0, a, 0, 0, rfl⟩, ?_⟩
    intro hg0
    exact ha (mem_singleton_iff.mpr (congrFun hg0 (7 : Fin 10)))
  · exact subset_closure ⟨hp, h0⟩

theorem complexProjectiveClosureCone_eq_closure :
    complexProjectiveClosureCone = closure (RawPrefix : Set (Coords ℂ)) := by
  ext p
  constructor
  · intro hp
    let Xc : Fin 10 → MvPolynomial (Fin 10) ℂ := X
    have hXc (i : Fin 10) : (Xc i).IsHomogeneous 1 := isHomogeneous_X ℂ i
    have eqOn {f g : MvPolynomial (Fin 10) ℂ} {d : ℕ} (hf : f.IsHomogeneous d)
        (hg : g.IsHomogeneous d) (hs : ∀ v ∈ (RawPrefix : Set (Coords ℂ)), eval v f = eval v g) :
        eval p f = eval p g := by
      have h := hp (f - g) d (hf.sub hg) (fun v hv => by simp [hs v hv.1])
      exact sub_eq_zero.mp (map_sub (eval p) f g ▸ h)
    have a := eqOn ((hXc 0).mul (hXc 3)) ((hXc 1).pow 2)
      (fun v hv => by simpa [Xc] using (raw_equations hv).1)
    have b := eqOn ((hXc 0).mul (hXc 4)) ((hXc 1).mul (hXc 2))
      (fun v hv => by simpa [Xc] using (raw_equations hv).2.1)
    have c := eqOn ((hXc 0).mul (hXc 5)) ((hXc 2).pow 2)
      (fun v hv => by simpa [Xc] using (raw_equations hv).2.2.1)
    have d := eqOn (((hXc 0).pow 2).mul (hXc 6)) ((hXc 1).pow 3)
      (fun v hv => by simpa [Xc] using (raw_equations hv).2.2.2.1)
    have e := eqOn ((hXc 0).mul ((hXc 6).pow 2)) ((hXc 3).pow 3)
      (fun v hv => by simpa [Xc] using (raw_equations hv).2.2.2.2.1)
    have f := eqOn ((hXc 3).mul (hXc 5)) ((hXc 4).pow 2)
      (fun v hv => by simpa [Xc] using (raw_equations hv).2.2.2.2.2)
    simp only [Xc, eval_mul, map_pow, eval_X] at a b c d e f
    exact (complex_locus p).2 ⟨a, b, c, d, e, f⟩
  · intro hp f _ _ hf
    rw [← closure_complexNonzeroPrefix] at hp
    exact closure_minimal hf (isClosed_eq (continuous_eval f) continuous_const) hp

theorem complexProjectiveClosureCone_iff_equations (p : Coords ℂ) :
    p ∈ complexProjectiveClosureCone ↔ Equations p := by
  rw [complexProjectiveClosureCone_eq_closure, complex_locus]

theorem real_mem_complexProjectiveClosureCone_iff_equations (p : Coords ℝ) :
    (fun i => (p i : ℂ)) ∈ complexProjectiveClosureCone ↔ Equations p := by
  rw [complexProjectiveClosureCone_iff_equations]
  simp only [Equations, ← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_inj]

end ToricDualSextics
