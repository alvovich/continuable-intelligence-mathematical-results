import SparseMomentExtension.ProjectivePrefix

/-!
# Retained polynomial products and symmetric Gram presentations
-/

open MvPolynomial Set
open scoped BigOperators

namespace SparseMomentExtension

section Gram

variable {ι σ : Type*} [Fintype ι]

/-- The function on lifted coordinates represented by a Gram matrix. -/
def quadraticForm (A : ι → ι → ℝ) (p : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * (p i * p j)

/-- Replace the lifted coordinates by the given polynomials. -/
noncomputable def gramLinear (m : ι → MvPolynomial σ ℝ) :
    (ι → ι → ℝ) →ₗ[ℝ] MvPolynomial σ ℝ where
  toFun A := ∑ i, ∑ j, A i j • (m i * m j)
  map_add' A B := by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r A := by simp [Pi.smul_apply, smul_smul, Finset.smul_sum]

/-- The span of the products of pairs of retained coordinates. -/
noncomputable def retainedSpan (m : ι → MvPolynomial σ ℝ) (s : Finset ι) :
    Submodule ℝ (MvPolynomial σ ℝ) :=
  Submodule.span ℝ {f | ∃ i ∈ s, ∃ j ∈ s, f = m i * m j}

/-- All actual evaluation lifts with free tail coordinates. -/
def rawLift (m : ι → MvPolynomial σ ℝ) (s : Finset ι) : Set (ι → ℝ) :=
  {p | ∃ x : σ → ℝ, ∀ i ∈ s, p i = eval x (m i) }

/-- The Gram-image cone for an actual real representative set. -/
noncomputable def gramCone (m : ι → MvPolynomial σ ℝ) (locus : Set (ι → ℝ)) :
    Set (MvPolynomial σ ℝ) :=
  {f | ∃ A : ι → ι → ℝ, (∀ i j, A i j = A j i) ∧
    gramLinear m A = f ∧ ∀ p ∈ locus, 0 ≤ quadraticForm A p}

/-- The ordinary cone of polynomials nonnegative at every real input. -/
def nonnegativeForm (σ : Type*) : Set (MvPolynomial σ ℝ) :=
  {f | ∀ x : σ → ℝ, 0 ≤ eval x f}

/-- The nonnegative homogeneous forms of the indicated degree. -/
def nonnegativeHomogeneousForm (σ : Type*) (d : ℕ) : Set (MvPolynomial σ ℝ) :=
  nonnegativeForm σ ∩ { f | f.IsHomogeneous d }

omit [Fintype ι] in
theorem nonnegative_inter_retained_eq_homogeneous (m : ι → MvPolynomial σ ℝ) (s : Finset ι)
    (d : ℕ) (hmonomial : ∀ i ∈ s, (m i).IsHomogeneous d) :
    nonnegativeForm σ ∩ (retainedSpan m s : Set (MvPolynomial σ ℝ)) =
      nonnegativeHomogeneousForm σ (d + d) ∩
        (retainedSpan m s : Set (MvPolynomial σ ℝ)) := by
  have hspan : retainedSpan m s ≤ homogeneousSubmodule σ ℝ (d + d) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, j, hj, rfl⟩
    exact (hmonomial i hi).mul (hmonomial j hj)
  ext f
  exact ⟨fun h => ⟨⟨h.1, hspan h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

theorem gram_eval (m : ι → MvPolynomial σ ℝ) (A : ι → ι → ℝ) (x : σ → ℝ) :
    eval x (gramLinear m A) = quadraticForm A (fun i ↦ eval x (m i)) := by
  simp [gramLinear, quadraticForm, smul_eq_C_mul]

theorem quadratic_eq_of_agree (s : Finset ι) (A : ι → ι → ℝ)
    (hs : ∀ i j, (i ∉ s ∨ j ∉ s) → A i j = 0) {p q : ι → ℝ}
    (h : ∀ i ∈ s, p i = q i) : quadraticForm A p = quadraticForm A q := by
  unfold quadraticForm
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · rw [h i hi, h j hj]
    · rw [hs i j (.inr hj), zero_mul, zero_mul]
  · rw [hs i j (.inl hi), zero_mul, zero_mul]

private noncomputable def oneEntry (i j : ι) : ι → ι → ℝ := by
  classical
  exact fun a b ↦ if a = i ∧ b = j then 1 else 0

private theorem gram_oneEntry (m : ι → MvPolynomial σ ℝ) (i j : ι) :
    gramLinear m (oneEntry i j) = m i * m j := by
  classical
  change (∑ a, ∑ b, oneEntry i j a b • (m a * m b)) = _
  rw [Finset.sum_eq_single i]
  · simp [oneEntry, ite_smul]
  · intro a _ ha
    simp [oneEntry, ha]
  · simp

/-- Every retained polynomial has a symmetric Gram matrix supported on its retained square. -/
theorem retained_has_gram (m : ι → MvPolynomial σ ℝ) (s : Finset ι)
    {f : MvPolynomial σ ℝ} (hf : f ∈ retainedSpan m s) :
    ∃ A : ι → ι → ℝ, (∀ i j, A i j = A j i) ∧
      (∀ i j, (i ∉ s ∨ j ∉ s) → A i j = 0) ∧ gramLinear m A = f := by
  classical
  change f ∈ Submodule.span ℝ {g | ∃ i ∈ s, ∃ j ∈ s, g = m i * m j} at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i, hi, j, hj, rfl⟩ := hg
    let A : ι → ι → ℝ := (2 : ℝ)⁻¹ • (oneEntry i j + oneEntry j i)
    have hsym (a b : ι) : A a b = A b a := by
      simp [A, oneEntry, Pi.smul_apply, add_comm, and_comm]
    have hs (a b : ι) (hab : a ∉ s ∨ b ∉ s) : A a b = 0 := by
      have hn (k : ι) (hk : k ∈ s) (a : ι) (ha : a ∉ s) : a ≠ k :=
        fun h => ha (h.symm ▸ hk)
      rcases hab with ha | hb
      · simp [A, oneEntry, Pi.smul_apply, hn i hi a ha, hn j hj a ha]
      · simp [A, oneEntry, Pi.smul_apply, hn i hi b hb, hn j hj b hb]
    refine ⟨A, hsym, hs, ?_⟩
    rw [show A = (2 : ℝ)⁻¹ • (oneEntry i j + oneEntry j i) from rfl,
      map_smul, map_add, gram_oneEntry, gram_oneEntry, mul_comm (m j) (m i)]
    rw [← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  | zero => exact ⟨0, by simp, by simp, map_zero _⟩
  | add f g _ _ hf hg =>
    obtain ⟨A, hA, hsA, hAm⟩ := hf
    obtain ⟨B, hB, hsB, hBm⟩ := hg
    refine ⟨A + B, ?_, ?_, by rw [map_add, hAm, hBm]⟩
    · intro i j
      simp [Pi.add_apply, hA i j, hB i j]
    · intro i j h
      simp [Pi.add_apply, hsA i j h, hsB i j h]
  | smul r f _ hf =>
    obtain ⟨A, hA, hsA, hAm⟩ := hf
    refine ⟨r • A, ?_, ?_, by rw [map_smul, hAm]⟩
    · intro i j
      simp [Pi.smul_apply, hA i j]
    · intro i j h
      simp [Pi.smul_apply, hsA i j h]

/-- The Gram section comparison follows from actual density of the raw evaluation lifts.
The density argument is separate from this polynomial and Gram-matrix step. -/
theorem gram_section_eq_of_density (m : ι → MvPolynomial σ ℝ) (s : Finset ι)
    (locus : Set (ι → ℝ)) (hdensity : locus = closure (rawLift m s)) :
    gramCone m locus ∩ (retainedSpan m s : Set (MvPolynomial σ ℝ)) =
      nonnegativeForm σ ∩ (retainedSpan m s : Set (MvPolynomial σ ℝ)) := by
  ext f
  constructor
  · rintro ⟨⟨A, _, hgram, hpos⟩, hs⟩
    refine ⟨?_, hs⟩
    intro x
    have hv : (fun i ↦ eval x (m i)) ∈ locus := by
      rw [hdensity]
      exact subset_closure ⟨x, fun _ _ => rfl⟩
    rw [← hgram, gram_eval]
    exact hpos _ hv
  · rintro ⟨hpos, hs⟩
    obtain ⟨A, hsym, hsupport, hgram⟩ := retained_has_gram m s hs
    refine ⟨⟨A, hsym, hgram, ?_⟩, hs⟩
    rw [hdensity]
    have hc : IsClosed {p : ι → ℝ | 0 ≤ quadraticForm A p} :=
      isClosed_le continuous_const (by unfold quadraticForm; fun_prop)
    apply closure_minimal ?_ hc
    intro p hp
    obtain ⟨x, hx⟩ := hp
    change 0 ≤ quadraticForm A p
    rw [quadratic_eq_of_agree s A hsupport hx, ← gram_eval, hgram]
    exact hpos x

/-- Projective evaluation lifts allow an arbitrary nonzero scale and arbitrary tails. -/
def projectiveRawLift (m : ι → MvPolynomial σ ℝ) (s : Finset ι) : Set (ι → ℝ) :=
  {p | ∃ x : σ → ℝ, ∃ c : ℝ, c ≠ 0 ∧ ∀ i ∈ s, p i = c * eval x (m i)}

theorem quadratic_scale (A : ι → ι → ℝ) (c : ℝ) (p : ι → ℝ) :
    quadraticForm A (fun i ↦ c * p i) = c ^ 2 * quadraticForm A p := by
  simp only [quadraticForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The Gram section comparison for projective generators, allowing the scale of both signs. -/
theorem gram_section_eq_of_projective_density (m : ι → MvPolynomial σ ℝ) (s : Finset ι)
    (locus : Set (ι → ℝ)) (hdensity : locus = closure (projectiveRawLift m s)) :
    gramCone m locus ∩ (retainedSpan m s : Set (MvPolynomial σ ℝ)) =
      nonnegativeForm σ ∩ (retainedSpan m s : Set (MvPolynomial σ ℝ)) := by
  ext f
  constructor
  · rintro ⟨⟨A, _, hgram, hpos⟩, hs⟩
    refine ⟨?_, hs⟩
    intro x
    have hv : (fun i ↦ eval x (m i)) ∈ locus := by
      rw [hdensity]
      exact subset_closure ⟨x, 1, one_ne_zero, fun i _ => (one_mul (eval x (m i))).symm⟩
    rw [← hgram, gram_eval]
    exact hpos _ hv
  · rintro ⟨hpos, hs⟩
    obtain ⟨A, hsym, hsupport, hgram⟩ := retained_has_gram m s hs
    refine ⟨⟨A, hsym, hgram, ?_⟩, hs⟩
    rw [hdensity]
    have hc : IsClosed {p : ι → ℝ | 0 ≤ quadraticForm A p} :=
      isClosed_le continuous_const (by unfold quadraticForm; fun_prop)
    apply closure_minimal ?_ hc
    intro p hp
    obtain ⟨x, c, _, hx⟩ := hp
    change 0 ≤ quadraticForm A p
    rw [quadratic_eq_of_agree s A hsupport hx, quadratic_scale, ← gram_eval, hgram]
    exact mul_nonneg (sq_nonneg c) (hpos x)

end Gram
end SparseMomentExtension
