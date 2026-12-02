import OrderConvexMasses.Boundary

/-!
# A two-site, two-test counterexample in dimension two
-/

open scoped ComplexOrder MatrixOrder

namespace OrderConvexMasses

open Matrix

abbrev Mass := Matrix (Fin 2) (Fin 2) ℂ

/-- Real diagonal entries, viewed as a complex Hermitian matrix. -/
noncomputable def diag (x y : ℝ) : Mass := Matrix.diagonal ![(x : ℂ), (y : ℂ)]

theorem diag_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ diag x y := by
  apply Matrix.PosSemidef.nonneg
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i
  · exact RCLike.nonneg_iff.mpr ⟨by simpa using hx, by simp⟩
  · exact RCLike.nonneg_iff.mpr ⟨by simpa using hy, by simp⟩

theorem diag_posDef {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : (diag x y).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i
  · exact RCLike.pos_iff.mpr ⟨by simpa using hx, by simp⟩
  · exact RCLike.pos_iff.mpr ⟨by simpa using hy, by simp⟩

theorem diag_sub (x y s t : ℝ) : diag x y - diag s t = diag (x - s) (y - t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

theorem diag_add (x y s t : ℝ) : diag x y + diag s t = diag (x + s) (y + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

@[simp] theorem budget_diag (x y : ℝ) : budget (diag x y) = x + y := by
  simp [budget, diag, trace_diagonal, Fin.sum_univ_two]

/-- The two-site equations are the finite mass equations for the trace and local tests. -/
theorem twoSite_eq_massSet (H : Mass) (T c : ℝ) :
    TwoSite H T c =
      massSet (![![(1 : Mass), 1], ![H, 0]] : Fin 2 → Fin 2 → Mass) ![T, c] 0 := by
  classical
  ext A
  constructor
  · rintro ⟨hA, B, hB, hs, hp⟩
    refine ⟨![A, B], ⟨?_, ?_⟩, rfl⟩
    · intro i
      fin_cases i
      · exact hA
      · exact hB
    · intro j
      fin_cases j
      · simpa [Fin.sum_univ_two, pair, budget] using hs
      · simpa [Fin.sum_univ_two, pair] using hp
  · rintro ⟨U, ⟨hU, hs⟩, rfl⟩
    exact ⟨hU 0, U 1, hU 1,
      by simpa [Fin.sum_univ_two, pair, budget] using hs 0,
      by simpa [Fin.sum_univ_two, pair] using hs 1⟩

/-- The signed test is supported only at the site of the exact mass. -/
noncomputable def signedTest : Mass := diag 1 (-1)

theorem signed_pair (A : Mass) : pair signedTest A = (A 0 0).re - (A 1 1).re := by
  simp [pair, signedTest, diag, Matrix.trace, Fin.sum_univ_two, sub_eq_add_neg]

theorem minimal_massSet (A : Mass) :
    A ∈ TwoSite signedTest 2 0 ↔ 0 ≤ A ∧ (A 0 0).re = (A 1 1).re ∧ budget A ≤ 2 := by
  rw [twoSite_iff 0, signed_pair, sub_eq_zero]
  tauto

/-- A forbidden rank-one increment with positive definite endpoints and upper gap. -/
theorem strict_rank_one_example :
    ∃ (A B : Mass) (u : Fin 2 → ℂ),
      A ∈ TwoSite signedTest 2 0 ∧ B ∈ TwoSite signedTest 2 0 ∧
      A.PosDef ∧ B.PosDef ∧ u ≠ 0 ∧ A + outer u ∉ TwoSite signedTest 2 0 ∧
      A < A + outer u ∧ (B - (A + outer u)).PosDef := by
  let A := diag (1 / 4) (1 / 4)
  let B := diag (3 / 4) (3 / 4)
  let u : Fin 2 → ℂ := ![1 / 2, 0]
  have houter : outer u = diag (1 / 4) 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [outer, vecMulVec_apply, u, diag, Complex.star_def]
  have hadd : A + outer u = diag (1 / 2) (1 / 4) := by
    rw [houter]
    change diag (1 / 4) (1 / 4) + diag (1 / 4) 0 = _
    rw [diag_add]
    norm_num
  have ha : A ∈ TwoSite signedTest 2 0 := by
    apply (minimal_massSet A).mpr
    refine ⟨diag_nonneg (by norm_num) (by norm_num), ?_, ?_⟩
    · norm_num [A, diag]
    · norm_num [A]
  have hb : B ∈ TwoSite signedTest 2 0 := by
    apply (minimal_massSet B).mpr
    refine ⟨diag_nonneg (by norm_num) (by norm_num), ?_, ?_⟩
    · norm_num [B, diag]
    · norm_num [B]
  refine ⟨A, B, u, ha, hb, diag_posDef (by norm_num) (by norm_num),
    diag_posDef (by norm_num) (by norm_num), ?_, ?_, ?_, ?_⟩
  · intro h
    have h₀ := congrFun h 0
    norm_num [u] at h₀
  · rw [hadd, minimal_massSet]
    norm_num [diag]
  · rw [lt_iff_le_and_ne]
    refine ⟨le_add_of_nonneg_right (outer_nonneg u), ?_⟩
    intro h
    rw [hadd] at h
    have h₀ := congrFun (congrFun h 0) 0
    norm_num [A, diag] at h₀
  · rw [hadd]
    change (diag (3 / 4) (3 / 4) - diag (1 / 2) (1 / 4)).PosDef
    rw [diag_sub]
    exact diag_posDef (by norm_num) (by norm_num)

/-- Both order gaps may be positive definite if the increment may have full rank. -/
theorem strict_gaps_example :
    ∃ A B X : Mass, A ∈ TwoSite signedTest 2 0 ∧ B ∈ TwoSite signedTest 2 0 ∧
      A.PosDef ∧ B.PosDef ∧ (X - A).PosDef ∧ (B - X).PosDef ∧
      X ∉ TwoSite signedTest 2 0 := by
  let A := diag (1 / 4) (1 / 4)
  let B := diag (3 / 4) (3 / 4)
  let X := diag (3 / 8) (5 / 8)
  have ha : A ∈ TwoSite signedTest 2 0 :=
    (minimal_massSet A).mpr
      ⟨diag_nonneg (by norm_num) (by norm_num), by norm_num [A, diag], by norm_num [A]⟩
  have hb : B ∈ TwoSite signedTest 2 0 :=
    (minimal_massSet B).mpr
      ⟨diag_nonneg (by norm_num) (by norm_num), by norm_num [B, diag], by norm_num [B]⟩
  refine ⟨A, B, X, ha, hb, diag_posDef (by norm_num) (by norm_num),
    diag_posDef (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · dsimp only [X, A]
    rw [diag_sub]
    exact diag_posDef (by norm_num) (by norm_num)
  · dsimp only [B, X]
    rw [diag_sub]
    exact diag_posDef (by norm_num) (by norm_num)
  · rw [minimal_massSet]
    norm_num [X, diag]

theorem minimal_example_failure : ¬ OrderConvex (TwoSite signedTest 2 0) := by
  obtain ⟨A, B, u, ha, hb, _, _, _, hf, hax, hxb⟩ := strict_rank_one_example
  exact fun h ↦ hf (h ha hb hax.le (Matrix.le_iff.mpr hxb.posSemidef))

end OrderConvexMasses
