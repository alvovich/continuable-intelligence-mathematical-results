import APQuadratic.Geometry

/-!
# Dimension one

In dimension one every exponent is valid: the sequence is constant after one cycle.
-/

set_option autoImplicit false

namespace APQuadratic

open Finset
open scoped InnerProductSpace

/-- In dimension one every exponent is valid. -/
theorem valid_dimension_one {d : ℕ} {P : Set (E 1) → Prop} (hP : ∀ S, P S → IsCPSet d S) (θ : ℝ) :
    ValidExponent 1 P θ := by
  intro m C hPC hne x hx
  obtain ⟨w, hw⟩ := hne
  have hconv : ∀ i, Convex ℝ (C i) := fun i => (hP _ (hPC i)).convex
  have hwC : ∀ i, w ∈ C i := Set.mem_iInter.1 hw
  obtain ⟨s, hs, hsw⟩ : ∃ s : ℝ, s * s = 1 ∧ s * w 0 ≤ s * x 0 0 := by
    rcases le_total (w 0) (x 0 0) with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  have hstep : ∀ k, s * w 0 ≤ s * x k 0 →
      s * w 0 ≤ s * x (k + 1) 0 ∧ s * x (k + 1) 0 ≤ s * x k 0 := by
    intro k hk
    have h := (hx k).inner_le (hconv _) (hwC _)
    rw [inner_eq_sum, Fin.sum_univ_one, PiLp.sub_apply, PiLp.sub_apply] at h
    have h' : (s * x k 0 - s * x (k + 1) 0) * (s * w 0 - s * x (k + 1) 0) ≤ 0 := by
      have e : (s * x k 0 - s * x (k + 1) 0) * (s * w 0 - s * x (k + 1) 0) =
          s * s * ((x k 0 - x (k + 1) 0) * (w 0 - x (k + 1) 0)) := by ring
      rw [e, hs, one_mul]
      exact h
    constructor
    · by_contra hcon
      push Not at hcon
      have h1 : 0 < (s * x k 0 - s * x (k + 1) 0) * (s * w 0 - s * x (k + 1) 0) :=
        mul_pos (by linarith) (by linarith)
      linarith
    · by_contra hcon
      push Not at hcon
      have h1 : 0 < (s * x k 0 - s * x (k + 1) 0) * (s * w 0 - s * x (k + 1) 0) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      linarith
  have hlow : ∀ k, s * w 0 ≤ s * x k 0 := by
    intro k
    induction k with
    | zero => exact hsw
    | succ k ih => exact (hstep k ih).1
  have hanti : ∀ k j, s * x (k + j) 0 ≤ s * x k 0 := by
    intro k j
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ((hstep (k + j) (hlow _)).2).trans ih
  obtain ⟨N, hN⟩ : ∃ N, N = m + 1 := ⟨_, rfl⟩
  -- the point after one cycle is common
  have hmem : x N ∈ ⋂ i, C i := by
    refine Set.mem_iInter.2 fun i => ?_
    have hiN : (i : ℕ) + 1 ≤ N := by have := i.2; omega
    have hi : x (i + 1) ∈ C i := by
      have h := (hx i).1
      have e : Fin.ofNat (m + 1) (i : ℕ) = i := by
        ext
        simp only [Fin.val_ofNat]
        exact Nat.mod_eq_of_lt i.2
      rwa [e] at h
    have h1 : s * x N 0 ≤ s * x (i + 1) 0 := by
      obtain ⟨j, hj⟩ : ∃ j, N = (i + 1 : ℕ) + j := ⟨N - (i + 1), by omega⟩
      rw [hj]
      exact hanti _ j
    have h2 := hlow N
    have hsne : s ≠ 0 := by
      rintro rfl
      norm_num at hs
    rcases h2.eq_or_lt with h3 | h3
    · have e : x N = w := by
        ext j
        rw [Subsingleton.elim j 0]
        exact (mul_left_cancel₀ hsne h3).symm
      rw [e]
      exact hwC i
    · set p := s * x N 0 - s * w 0 with hp
      set q := s * x (i + 1) 0 - s * w 0 with hq
      have hq0 : 0 < q := by linarith
      have hp0 : 0 ≤ p := by linarith
      have hpq : p / q ≤ 1 := by rw [div_le_one hq0]; linarith
      have e : x N = (1 - p / q) • w + (p / q) • x (i + 1) := by
        ext j
        rw [Subsingleton.elim j 0]
        refine mul_left_cancel₀ hsne ?_
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have e1 : s * ((1 - p / q) * w 0 + p / q * x (i + 1) 0) = s * w 0 + p / q * q := by
          rw [hq]; ring
        rw [e1, div_mul_cancel₀ _ hq0.ne', hp]
        ring
      rw [e]
      exact hconv i (hwC i) hi (by linarith) (by positivity) (by ring)
  have hconst : ∀ k, N ≤ k → ‖x k - x N‖ = 0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [sub_self, norm_zero]
    | succ k hk ih =>
      have h := (hx k).fejer (hconv _) (Set.mem_iInter.1 hmem _)
      rw [ih] at h
      have h1 := sq_nonneg ‖x k - x (k + 1)‖
      have h2 : ‖x (k + 1) - x N‖ ^ 2 ≤ 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
  have hterm : ∀ j, 0 ≤ ‖x j - x N‖ * (j : ℝ) ^ θ := fun j => by positivity
  refine ⟨x N, hmem, ∑ j ∈ range N, ‖x j - x N‖ * (j : ℝ) ^ θ, fun k hk => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rcases Nat.lt_or_ge k N with h | h
  · have h1 : ‖x k - x N‖ * (k : ℝ) ^ θ ≤ ∑ j ∈ range N, ‖x j - x N‖ * (j : ℝ) ^ θ :=
      single_le_sum (f := fun j : ℕ => ‖x j - x N‖ * (j : ℝ) ^ θ) (fun j _ => hterm j)
        (mem_range.2 h)
    have h2 : (k : ℝ) ^ θ * (k : ℝ) ^ (-θ) = 1 := by
      rw [← Real.rpow_add hk0, add_neg_cancel, Real.rpow_zero]
    calc ‖x k - x N‖ = ‖x k - x N‖ * (k : ℝ) ^ θ * (k : ℝ) ^ (-θ) := by
          rw [mul_assoc, h2, mul_one]
      _ ≤ _ := by gcongr
  · rw [hconst k h]
    exact mul_nonneg (sum_nonneg fun j _ => hterm j) (by positivity)

/-- In dimension one every exponent is valid for convex quadratic sets and for convex polynomial
sets. -/
theorem dimension_one (d : ℕ) (θ : ℝ) :
    ValidExponent 1 IsConvexQuadraticSet θ ∧ ValidExponent 1 (IsConvexPolynomialSet d) θ :=
  ⟨valid_dimension_one (fun _ hS => hS.isCPSet) θ, valid_dimension_one (fun _ hS => hS.isCPSet) θ⟩

end APQuadratic
