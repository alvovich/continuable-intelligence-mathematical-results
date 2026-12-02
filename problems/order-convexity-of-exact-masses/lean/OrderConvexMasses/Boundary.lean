import OrderConvexMasses.LocalTest
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Minimal matrix, support and test dimensions
-/

open scoped ComplexOrder MatrixOrder

namespace OrderConvexMasses

open Matrix

variable {n ι k : Type*} [Fintype n] [Fintype ι]

/-- A strictly positive test has positive pairing with every nonzero positive mass. -/
theorem pair_pos_of_posDef {H A : Matrix n n ℂ} (hH : H.PosDef)
    (hA : 0 ≤ A) (hne : A ≠ 0) : 0 < pair H A := by
  obtain ⟨m, u, hsum⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hA.posSemidef
  have hdecomp : A = ∑ i, outer (u i) := hsum
  have hu : ∃ i, u i ≠ 0 := by
    by_contra! hu
    apply hne
    rw [hdecomp]
    simp [hu, outer]
  obtain ⟨i, hi⟩ := hu
  have hpair (s : Finset (Fin m)) :
      pair H (∑ j ∈ s, outer (u j)) = ∑ j ∈ s, pair H (outer (u j)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, pair_add, ih]
  rw [hdecomp, hpair]
  exact lt_of_lt_of_le
    (show 0 < pair H (outer (u i)) by
      rw [pair_outer]
      exact (RCLike.pos_iff.mp (hH.dotProduct_mulVec_pos hi)).1)
    (Finset.single_le_sum
      (fun j _ ↦ pair_nonneg_of_nonneg hH.posSemidef (outer_nonneg (u j)).posSemidef)
      (Finset.mem_univ i))

/-- A fixed positive-definite trace level has no distinct comparable elements. -/
theorem level_orderConvex_of_posDef {H : Matrix n n ℂ} {M : Set (Matrix n n ℂ)}
    (hH : H.PosDef) (c : ℝ) (hM : ∀ A ∈ M, pair H A = c) :
    OrderConvex M := by
  intro A B X hA hB hAX hXB
  have hab := hAX.trans hXB
  have hD : 0 ≤ B - A := (Matrix.le_iff.mp hab).nonneg
  have hB' : pair H B = pair H A + pair H (B - A) := by
    rw [← pair_add, show A + (B - A) = B by abel]
  have hAc := hM A hA
  have hBc := hM B hB
  have hEq : B - A = 0 := by
    by_contra hne
    linarith [pair_pos_of_posDef hH hD hne]
  have hab' : B = A := sub_eq_zero.mp hEq
  have hx : X = A := le_antisymm (hab' ▸ hXB) hAX
  rwa [hx]

/-- Under an indefinite local test, order convexity is equivalent to trace saturation
of every feasible mass. -/
theorem twoSite_orderConvex_iff_no_slack {H : Matrix n n ℂ} {T c : ℝ} (i : n)
    (hH : H.IsHermitian) (hp : ¬ H.PosSemidef) (hn : ¬ (-H).PosSemidef) :
    OrderConvex (TwoSite H T c) ↔ ∀ A ∈ TwoSite H T c, budget A = T := by
  classical
  constructor
  · intro h A hA
    apply le_antisymm ((twoSite_iff i T c).mp hA).2.1
    by_contra! hlt
    exact twoSite_failure_of_slack i hA hlt hH hp hn h
  · intro h
    apply level_orderConvex_of_posDef (H := (1 : Matrix n n ℂ)) Matrix.PosDef.one T
    intro A hA
    simpa [pair, budget] using h A hA

/-- Exact masses with one test, when another site can carry the residual datum. -/
theorem oneTest_massSet_iff {H : ι → Matrix n n ℂ} (hH : ∀ i, (H i).PosSemidef)
    {i₀ j : ι} (hj : j ≠ i₀) {C : Matrix n n ℂ} (hC : 0 ≤ C) (hpair : 0 < pair (H j) C)
    (t : ℝ) (A : Matrix n n ℂ) :
    A ∈ massSet (fun _ : Unit ↦ H) (fun _ ↦ t) i₀ ↔ 0 ≤ A ∧ pair (H i₀) A ≤ t := by
  classical
  constructor
  · rintro ⟨U, ⟨hU, heq⟩, rfl⟩
    refine ⟨hU i₀, ?_⟩
    have ht : ∑ i, pair (H i) (U i) = t := heq ()
    rw [← ht]
    exact Finset.single_le_sum (fun i _ ↦ pair_nonneg_of_nonneg (hH i) (hU i).posSemidef)
      (Finset.mem_univ i₀)
  · rintro ⟨ha, hp⟩
    let r := (t - pair (H i₀) A) / pair (H j) C
    have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hp) hpair.le
    have hC' : 0 ≤ r • C := by
      obtain ⟨G, hG⟩ := (nonneg_iff_gram C).mp hC
      apply (nonneg_iff_gram _).mpr
      refine ⟨Real.sqrt r • G, ?_⟩
      rw [hG, conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul,
        Real.mul_self_sqrt hr]
    let U : ι → Matrix n n ℂ := fun i ↦ if i = i₀ then A else if i = j then r • C else 0
    refine ⟨U, ⟨?_, ?_⟩, by simp [U]⟩
    · intro i
      by_cases hi : i = i₀
      · simp [U, hi, ha]
      by_cases hi' : i = j
      · simpa [U, hi', hj] using hC'
      · simp [U, hi, hi']
    · intro _
      change ∑ i, pair (H i) (U i) = t
      have hpairs (i : ι) : pair (H i) (U i) =
          (if i = i₀ then pair (H i₀) A else 0) + (if i = j then r * pair (H j) C else 0) := by
        by_cases hi : i = i₀
        · subst i
          simp [U, Ne.symm hj]
        by_cases hi' : i = j
        · subst i
          simp [U, hj]
        · simp [U, hi, hi']
      simp_rw [hpairs]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      dsimp [r]
      rw [div_mul_cancel₀ _ hpair.ne']
      ring

/-- The one-test model is order convex. -/
theorem oneTest_orderConvex {H : ι → Matrix n n ℂ} (hH : ∀ i, (H i).PosSemidef)
    {i₀ j : ι} (hj : j ≠ i₀) {C : Matrix n n ℂ} (hC : 0 ≤ C) (hpair : 0 < pair (H j) C)
    (t : ℝ) : OrderConvex (massSet (fun _ : Unit ↦ H) (fun _ ↦ t) i₀) := by
  intro A B X ha hb hax hxb
  have ha' := (oneTest_massSet_iff hH hj hC hpair t A).mp ha
  have hb' := (oneTest_massSet_iff hH hj hC hpair t B).mp hb
  exact (oneTest_massSet_iff hH hj hC hpair t X).mpr
    ⟨ha'.1.trans hax, (pair_mono (hH i₀) hxb).trans hb'.2⟩

/-- At a single site, any positive definite test makes the exact masses an antichain. -/
theorem oneSite_orderConvex [Subsingleton ι] {F : k → ι → Matrix n n ℂ} {y : k → ℝ}
    (i₀ : ι) (j : k) (h : (F j i₀).PosDef) : OrderConvex (massSet F y i₀) := by
  classical
  apply level_orderConvex_of_posDef h (y j)
  rintro A ⟨U, hU, rfl⟩
  have hsite : (Finset.univ : Finset ι) = {i₀} := by
    ext i
    simp [Subsingleton.elim i i₀]
  simpa [hsite] using hU.2 j

/-- A positive definite test at each of two distinct sites gives order convexity. -/
theorem oneTest_orderConvex_of_posDef {H : ι → Matrix n n ℂ} (hH : ∀ i, (H i).PosDef)
    {i₀ j : ι} (hj : j ≠ i₀) (i : n) (t : ℝ) :
    OrderConvex (massSet (fun _ : Unit ↦ H) (fun _ ↦ t) i₀) := by
  classical
  have hI : (1 : Matrix n n ℂ) ≠ 0 := by
    intro hz
    simpa using congrArg (fun A : Matrix n n ℂ ↦ A i i) hz
  exact oneTest_orderConvex (fun x ↦ (hH x).posSemidef) hj
    Matrix.PosSemidef.one.nonneg (pair_pos_of_posDef (hH j) Matrix.PosSemidef.one.nonneg hI) t

/-- Any convex subset of the scalar line contains the interval between two of its elements. -/
theorem scalar_interval {S : Set ℝ} (hS : Convex ℝ S) {a b x : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hax : a ≤ x) (hxb : x ≤ b) : x ∈ S :=
  hS.ordConnected.out ha hb ⟨hax, hxb⟩

end OrderConvexMasses
