import SparseMomentExtension.SphereDual
import SparseMomentExtension.LastPure

/-!
# The mass bound and closedness of the sparse moment cone

If the retained monomials have no common zero on the unit sphere, the sum `h` of their
squares has a positive minimum `δ` there. A sparse moment functional
`L = r(∑ₖ wₖ ev(xₖ))` with masses `wₖ ≥ 0` at sphere points `xₖ` satisfies
`δ ∑ₖ wₖ ≤ L(h)`, so the masses are bounded by `L(h)/δ`. Normalizing the restricted
sphere evaluations by their value at `h` gives a compact set on the slice `L(h) = 1`
whose conic hull is the sparse moment cone, which is therefore closed.
-/

open MvPolynomial Set
open scoped BigOperators

namespace SparseMomentExtension

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- The sum of the squares of the retained prefix monomials. -/
noncomputable def retainedSquareSum (a : κ → ℕ) [Fintype (LexMonomialIndex a)] :
    MvPolynomial κ ℝ :=
  ∑ i ∈ lexRetained a, lexMonomial a i * lexMonomial a i

theorem retainedSquareSum_mem_span (a : κ → ℕ) [Fintype (LexMonomialIndex a)] :
    retainedSquareSum a ∈ retainedSpan (lexMonomial a) (lexRetained a) :=
  Submodule.sum_mem _ fun i hi ↦ Submodule.subset_span ⟨i, hi, i, hi, rfl⟩

theorem eval_retainedSquareSum (a : κ → ℕ) [Fintype (LexMonomialIndex a)] (x : κ → ℝ) :
    eval x (retainedSquareSum a) = ∑ i ∈ lexRetained a, eval x (lexMonomial a i) ^ 2 := by
  simp [retainedSquareSum, map_sum, sq]

theorem eval_lexMonomial_inl (a : κ → ℕ) (j : PrefixExponent a) (x : κ → ℝ) :
    eval x (lexMonomial a (.inl j)) = evalPowers (lexExponents a) x j := by
  rw [lexMonomial_eval]
  rfl

/-- Without a common zero on the sphere, the retained square sum is positive there. -/
theorem retainedSquareSum_pos (a : κ → ℕ) [Fintype (LexMonomialIndex a)] (x : κ → ℝ)
    (hx : ∃ i : PrefixExponent a, evalPowers (lexExponents a) x i ≠ 0) :
    0 < eval x (retainedSquareSum a) := by
  classical
  obtain ⟨j, hj⟩ := hx
  have hmem : (.inl j : LexMonomialIndex a) ∈ lexRetained a := by simp [lexRetained]
  rw [eval_retainedSquareSum]
  have hterm : 0 < eval x (lexMonomial a (.inl j)) ^ 2 := by
    rw [eval_lexMonomial_inl]
    exact sq_pos_of_ne_zero hj
  exact hterm.trans_le (Finset.single_le_sum (f := fun i ↦ eval x (lexMonomial a i) ^ 2)
    (fun i _ ↦ sq_nonneg _) hmem)

/-- The retained square sum has a positive minimum `δ` on the unit sphere. -/
theorem retainedSquareSum_min_pos (a : κ → ℕ) [Fintype (LexMonomialIndex a)]
    (hno : ∀ x : κ → ℝ, (∑ j, x j ^ 2) = 1 →
      ∃ i : PrefixExponent a, evalPowers (lexExponents a) x i ≠ 0) :
    ∃ δ > 0, ∀ x ∈ formSphere κ, δ ≤ eval x (retainedSquareSum a) := by
  rcases (formSphere κ).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, by simp [he]⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := isCompact_formSphere.exists_isMinOn hne
      (MvPolynomial.continuous_eval (retainedSquareSum a)).continuousOn
    exact ⟨eval x₀ (retainedSquareSum a), retainedSquareSum_pos a x₀ (hno x₀ hx₀),
      fun x hx ↦ hmin hx⟩

section Coordinates

variable (a : κ → ℕ) [Fintype (FormExponent κ (doubledDegree a))]
  [Fintype (ProductExponent a)] [Fintype (LexMonomialIndex a)]

omit [Fintype (FormExponent κ (doubledDegree a))] in
/-- Sparse coordinates of the retained square sum `h`. -/
theorem exists_retainedSquareSum_coords :
    ∃ y : ProductCoords a,
      polynomialOf (fun i : ProductExponent a ↦ i.val.val) y = retainedSquareSum a := by
  have h := retainedSquareSum_mem_span a
  rw [← productCoords_range] at h
  exact h

omit [Fintype (LexMonomialIndex a)] in
theorem restrict_formEvaluation_apply (x : κ → ℝ) (y : ProductCoords a) :
    restrictProductFunctional a (formEvaluation a x) y =
      eval x (polynomialOf (fun i : ProductExponent a ↦ i.val.val) y) := by
  change eval x (fullPolynomial a (insertProductCoords a y)) = _
  rw [fullPolynomial, polynomial_insertProductCoords]

/-- The mass bound: a sparse moment functional `L = r(∑ₖ wₖ ev(xₖ))` with masses `wₖ ≥ 0`
at points `xₖ` of the unit sphere has total mass at most `L(h)/δ`. -/
theorem sparse_mass_le (y : ProductCoords a)
    (hy : polynomialOf (fun i : ProductExponent a ↦ i.val.val) y = retainedSquareSum a)
    {δ : ℝ} (hδ : 0 < δ) (hmin : ∀ x ∈ formSphere κ, δ ≤ eval x (retainedSquareSum a))
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → κ → ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hx : ∀ k ∈ s, x k ∈ formSphere κ) :
    ∑ k ∈ s, w k ≤
      restrictProductFunctional a (∑ k ∈ s, w k • formEvaluation a (x k)) y / δ := by
  rw [le_div_iff₀ hδ, map_sum, Finset.sum_mul]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, restrict_formEvaluation_apply, hy,
    smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hmin (x k) (hx k hk)) (hw k hk)

omit [Fintype (LexMonomialIndex a)] in
/-- Every sparse moment functional is represented by finitely many nonnegative masses on
the unit sphere. -/
theorem sparseMoment_exists_sphere_atoms [Nonempty κ] (hdegree : 0 < ∑ j, a j)
    {L : ProductCoords a →L[ℝ] ℝ} (hL : L ∈ sparseMomentImage a) :
    ∃ (s : Finset (κ → ℝ)) (w : (κ → ℝ) → ℝ), (∀ x ∈ s, 0 ≤ w x) ∧ (∀ x ∈ s, x ∈ formSphere κ) ∧
      L = restrictProductFunctional a (∑ x ∈ s, w x • formEvaluation a x) := by
  classical
  obtain ⟨Λ, hΛ, rfl⟩ := hL
  have hhull : Λ ∈ PointedCone.hull ℝ (sphereEvaluationSet a) := by
    have h := full_positive_dual_eq_sphere_cone a hdegree
    rw [Set.ext_iff] at h
    exact (h Λ).1 hΛ
  obtain ⟨c, hcs, hc0, hcsum⟩ := PointedCone.mem_hull_set.mp hhull
  have hpre (e) (he : e ∈ c.support) : ∃ x ∈ formSphere κ, formEvaluation a x = e := hcs he
  choose! pt hpt hpte using hpre
  let s := c.support.image pt
  have hinj : Set.InjOn pt c.support := by
    intro e he f hf hef
    rw [← hpte e he, ← hpte f hf, hef]
  refine ⟨s, fun x ↦ c (formEvaluation a x), fun x _ ↦ hc0 _, ?_, ?_⟩
  · intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact hpt e he
  · rw [← hcsum, Finsupp.sum, Finset.sum_image hinj]
    congr 1
    refine Finset.sum_congr rfl fun e he ↦ ?_
    simp only [hpte e he]

omit [Fintype (LexMonomialIndex a)] in
/-- Without a common zero on the sphere, the sparse moment cone is closed. -/
theorem isClosed_sparseMomentImage_of_no_common_zero (hdegree : 0 < ∑ j, a j)
    (hno : ∀ x : κ → ℝ, (∑ j, x j ^ 2) = 1 →
      ∃ i : PrefixExponent a, evalPowers (lexExponents a) x i ≠ 0) :
    IsClosed (sparseMomentImage a) := by
  let _ : Fintype (LexMonomialIndex a) := Fintype.ofFinite _
  have hne : Nonempty κ := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hdegree
  obtain ⟨δ, hδ, hmin⟩ := retainedSquareSum_min_pos a hno
  obtain ⟨y, hy⟩ := exists_retainedSquareSum_coords a
  let R := restrictProductFunctional a
  let φ : (ProductCoords a →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ y
  let S := sphereEvaluationSet a
  let T := R '' S
  have hφT : ∀ L ∈ T, δ ≤ φ L := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change δ ≤ R (formEvaluation a x) y
    rw [restrict_formEvaluation_apply, hy]
    exact hmin x hx
  have hφpos : ∀ L ∈ T, 0 < φ L := fun L hL ↦ hδ.trans_le (hφT L hL)
  let N : (ProductCoords a →L[ℝ] ℝ) → (ProductCoords a →L[ℝ] ℝ) := fun L ↦ (φ L)⁻¹ • L
  let S' := N '' T
  have hT : IsCompact T :=
    ((isCompact_formSphere (κ := κ)).image (continuous_formEvaluation a)).image R.continuous
  have hS' : IsCompact S' := hT.image_of_continuousOn
    (((φ.continuous.continuousOn).inv₀ fun L hL ↦ (hφpos L hL).ne').smul continuousOn_id)
  have hS'ne : S'.Nonempty := ((nonempty_formSphere.image _).image R).image N
  have hunit : ∀ L ∈ S', φ L = 1 := by
    rintro _ ⟨L, hL, rfl⟩
    change φ ((φ L)⁻¹ • L) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hφpos L hL).ne']
  have hclosed := isClosed_hull_of_compact_normalized S' hS' hS'ne φ hunit
  have heq : sparseMomentImage a = (PointedCone.hull ℝ S' : Set _) := by
    have hfull := full_positive_dual_eq_sphere_cone a hdegree
    unfold sparseMomentImage
    rw [hfull]
    let Rl : (FormCoords κ (doubledDegree a) →L[ℝ] ℝ) →ₗ[ℝ] (ProductCoords a →L[ℝ] ℝ) := R
    let Rn := Rl.restrictScalars {c : ℝ // 0 ≤ c}
    apply subset_antisymm
    · have hle : PointedCone.hull ℝ S ≤ Submodule.comap Rn (PointedCone.hull ℝ S') := by
        apply Submodule.span_le.mpr
        intro Λ hΛ
        have hRT : R Λ ∈ T := ⟨Λ, hΛ, rfl⟩
        change R Λ ∈ PointedCone.hull ℝ S'
        have hsplit : R Λ = φ (R Λ) • N (R Λ) := by
          change R Λ = φ (R Λ) • ((φ (R Λ))⁻¹ • R Λ)
          rw [smul_smul, mul_inv_cancel₀ (hφpos _ hRT).ne', one_smul]
        rw [hsplit]
        exact (PointedCone.hull ℝ S').smul_mem (hφpos _ hRT).le
          (PointedCone.subset_hull ⟨R Λ, hRT, rfl⟩)
      rintro _ ⟨Λ, hΛ, rfl⟩
      exact hle hΛ
    · have hle : PointedCone.hull ℝ S' ≤ Submodule.map Rn (PointedCone.hull ℝ S) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨_, ⟨Λ, hΛ, rfl⟩, rfl⟩
        have hRT : R Λ ∈ T := ⟨Λ, hΛ, rfl⟩
        refine ⟨(φ (R Λ))⁻¹ • Λ, ?_, ?_⟩
        · exact (PointedCone.hull ℝ S).smul_mem (inv_nonneg.mpr (hφpos _ hRT).le)
            (PointedCone.subset_hull hΛ)
        · change R ((φ (R Λ))⁻¹ • Λ) = (φ (R Λ))⁻¹ • R Λ
          rw [map_smul]
      intro L hL
      obtain ⟨Λ, hΛ, he⟩ := Submodule.mem_map.mp (hle hL)
      exact ⟨Λ, hΛ, he⟩
  rw [heq]
  exact hclosed

end Coordinates

end SparseMomentExtension
