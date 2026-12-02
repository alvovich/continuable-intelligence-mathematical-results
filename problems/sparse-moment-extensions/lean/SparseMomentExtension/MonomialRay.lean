import SparseMomentExtension.ProjectivePrefix

/-!
# The real ray approaching a prescribed monomial face
-/

open Set Filter
open scoped Topology

namespace SparseMomentExtension

section

variable {ι κ τ : Type*} [Fintype κ]

/-- Evaluate one degree vector of a fixed monomial family. -/
def evalPowers {K : Type*} [CommMonoid K] (a : ι → κ → ℕ) (x : κ → K) (i : ι) : K :=
  ∏ j, x j ^ a i j

/-- Affine representatives of a projective monomial lift with arbitrary tail coordinates. -/
def projectiveGenerators {K : Type*} [Field K] (a : ι → κ → ℕ) : Set ((ι ⊕ τ) → K) :=
  {p | ∃ x : κ → K, ∃ c : K, c ≠ 0 ∧ ∀ i : ι, p (.inl i) = c * evalPowers a x i}

theorem evalPowers_div_pow (a : ι → κ → ℕ) (x : κ → ℝ) (w : κ → ℕ)
    (t : ℝ) (i : ι) :
    evalPowers a (fun j ↦ x j / t ^ w j) i =
      evalPowers a x i / t ^ (∑ j, w j * a i j) := by
  simp only [evalPowers, div_pow, Finset.prod_div_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum]

/-- Once the exposing weight and nonzero monomial parameters have been recovered,
the real representative is reached by a polynomial ray. The tail stays fixed. -/
theorem mem_closure_projectiveGenerators_of_face_parameters
    (a : ι → κ → ℕ) (p : (ι ⊕ τ) → ℝ) (w : κ → ℕ) (b : ℕ)
    (x : κ → ℝ) (c : ℝ) (hc : c ≠ 0)
    (hbound : ∀ i, (∑ j, w j * a i j) ≤ b)
    (hcoordinates : ∀ i, p (.inl i) =
      if (∑ j, w j * a i j) = b then c * evalPowers a x i else 0) :
    p ∈ closure (projectiveGenerators a) := by
  classical
  let curve (t : ℝ) : (ι ⊕ τ) → ℝ := Sum.elim
    (fun i ↦ c * evalPowers a x i * t ^ (b - ∑ j, w j * a i j)) (fun j ↦ p (.inr j))
  have hcurve : Continuous curve := by
    unfold curve
    apply continuous_pi
    intro k
    cases k with
    | inl i => exact continuous_const.mul (continuous_id.pow _)
    | inr _ => exact continuous_const
  have hzero : curve 0 = p := by
    ext k
    cases k with
    | inl i =>
      change c * evalPowers a x i * 0 ^ (b - ∑ j, w j * a i j) = p (.inl i)
      rw [hcoordinates i]
      split
      · rename_i he
        simp [he]
      · rename_i hn
        have hp : b - ∑ j, w j * a i j ≠ 0 := Nat.ne_of_gt
          (Nat.sub_pos_of_lt (lt_of_le_of_ne (hbound i) hn))
        simp [zero_pow hp]
    | inr _ => rfl
  have ht : Tendsto curve (𝓝[≠] (0 : ℝ)) (𝓝 p) := by
    rw [← hzero]
    exact hcurve.continuousAt.continuousWithinAt
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with t ht
  have htn : t ≠ 0 := by simpa using ht
  refine ⟨fun j ↦ x j / t ^ w j, c * t ^ b, mul_ne_zero hc (pow_ne_zero _ htn), fun i ↦ ?_⟩
  rw [evalPowers_div_pow]
  change c * evalPowers a x i * t ^ (b - ∑ j, w j * a i j) =
    c * t ^ b * (evalPowers a x i / t ^ (∑ j, w j * a i j))
  let e := ∑ j, w j * a i j
  change c * evalPowers a x i * t ^ (b - e) = c * t ^ b * (evalPowers a x i / t ^ e)
  rw [← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero e htn)).mpr
  rw [mul_assoc (c * evalPowers a x i), ← pow_add, Nat.sub_add_cancel (hbound i)]
  ring

end

end SparseMomentExtension
