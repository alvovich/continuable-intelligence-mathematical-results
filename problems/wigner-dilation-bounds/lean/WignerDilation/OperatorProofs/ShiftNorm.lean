import WignerDilation.OperatorProofs.DilationEquivalence
import Mathlib.Analysis.InnerProductSpace.Orthonormal

open WignerDilation.OperatorProofs.Support

namespace WignerDilation.OperatorProofs

open scoped BigOperators InnerProductSpace
open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Hilbert-space real part of an isometry with a unit vector orthogonal to its
range has exact norm two before dividing by two. -/
theorem isometry_add_adjoint_norm {V : H →L[ℂ] H} (hV : Isometry V)
    (v : H) (hv : ‖v‖ = 1) (h0 : V.adjoint v = 0) :
    ‖V + star V‖ = 2 := by
  let w : ℕ → H := fun n ↦ Nat.rec v (fun _ y ↦ V y) n
  have hw0 : w 0 = v := rfl
  have hws (n : ℕ) : w (n + 1) = V (w n) := rfl
  have hin := V.inner_map_map_iff_adjoint_comp_self.mpr
    (V.isometry_iff_adjoint_comp_self.mp hV)
  have ho (m n : ℕ) : ⟪w m, w n⟫_ℂ = if m = n then 1 else 0 := by
    induction m generalizing n with
    | zero =>
      cases n with
      | zero => simp [hw0, inner_self_eq_norm_sq_to_K, hv]
      | succ n => rw [hws, hw0, ← adjoint_inner_left, h0]; simp
    | succ m hm =>
      cases n with
      | zero => rw [hws, hw0, ← adjoint_inner_right, h0]; simp
      | succ n => rw [hws, hws, hin, hm]; simp
  let x (n : ℕ) := ∑ i ∈ Finset.range n, w i
  have hxx (n : ℕ) : ⟪x n, x n⟫_ℂ = n := by
    simp only [x, sum_inner, inner_sum, ho, Finset.sum_ite_eq', Finset.mem_range]
    exact Finset.sum_congr rfl (fun _ hi ↦ if_pos (Finset.mem_range.mp hi)) |>.trans
      (by simp)
  have hxV (n : ℕ) : ⟪x (n + 1), V (x (n + 1))⟫_ℂ = n := by
    simp only [x, map_sum, sum_inner, inner_sum, ← hws, ho]
    simp only [Finset.sum_ite_eq', Finset.mem_range]
    rw [Finset.sum_range_succ]
    simp only [lt_self_iff_false, if_false, add_zero, Nat.succ_lt_succ_iff]
    exact Finset.sum_congr rfl (fun _ hi ↦ if_pos (Finset.mem_range.mp hi)) |>.trans
      (by simp)
  have hxA (n : ℕ) : ⟪x (n + 1), V.adjoint (x (n + 1))⟫_ℂ = n := by
    rw [adjoint_inner_right, ← inner_conj_symm]
    simp [hxV n]
  have hnormV : ‖V‖ ≤ 1 := by
    apply opNorm_le_bound V zero_le_one
    intro y
    simp only [one_mul]
    rw [← dist_zero_right, ← map_zero V, hV.dist_eq, dist_zero_right]
  refine le_antisymm ((norm_add_le _ _).trans (by rw [norm_star]; linarith)) ?_
  by_contra! hlt
  let a := ‖V + star V‖
  have ha : a < 2 := hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (a / (2 - a))
  have h1 : 2 * (n : ℝ) ≤ a * ((n : ℝ) + 1) := by
    let y := x (n + 1)
    have h2 : ‖y‖ ^ 2 = (n : ℝ) + 1 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
      change (⟪x (n + 1), x (n + 1)⟫_ℂ).re = _
      rw [hxx]
      simp
    have h3 : (⟪y, (V + star V) y⟫_ℂ).re = 2 * (n : ℝ) := by
      simp [y, star_eq_adjoint, inner_add_right, hxV, hxA]
      ring
    calc
      2 * (n : ℝ) = (⟪y, (V + star V) y⟫_ℂ).re := h3.symm
      _ ≤ ‖y‖ * ‖(V + star V) y‖ := re_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ ‖y‖ * (a * ‖y‖) :=
        mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
      _ = a * ((n : ℝ) + 1) := by rw [← h2]; ring
  have hh := (div_lt_iff₀ (sub_pos.mpr ha)).mp hn
  nlinarith

end WignerDilation.OperatorProofs
