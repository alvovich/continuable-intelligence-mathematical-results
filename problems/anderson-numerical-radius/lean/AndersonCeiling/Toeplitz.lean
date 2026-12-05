import AndersonCeiling.Statement

/-!
# Linear algebra of the window

The matrix `(w ^ |ℓ - j| w ^ (-j))` is nonsingular for `0 < w < 1`, and the solutions of convergent
linear systems with nonsingular limit converge.
-/

set_option autoImplicit false

namespace AndersonCeiling

open Finset Filter
open scoped Topology

/-- The kernel of the matrix `(w ^ |ℓ - j|)` is trivial. -/
theorem toeplitz_injective {w : ℝ} (hw1 : w ^ 2 ≠ 1) (m : ℕ) (c : ℕ → ℝ)
    (h : ∀ ℓ, ℓ ≤ m → ∑ j ∈ range (m + 1), w ^ ((ℓ - j) + (j - ℓ)) * c j = 0) :
    ∀ j, j ≤ m → c j = 0 := by
  set f : ℕ → ℝ := fun ℓ => ∑ j ∈ range (m + 1), w ^ ((ℓ - j) + (j - ℓ)) * c j with hf
  set g : ℕ → ℝ := fun ℓ => ∑ j ∈ range (m + 1), (if j ≤ ℓ then w ^ (ℓ - j) * c j else 0) with hg
  have hfg : ∀ ℓ, f ℓ - w * f (ℓ + 1) = (1 - w ^ 2) * g ℓ := by
    intro ℓ
    simp only [hf, hg]
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · have e1 : (ℓ - j) + (j - ℓ) = ℓ - j := by omega
      have e2 : (ℓ + 1 - j) + (j - (ℓ + 1)) = (ℓ - j) + 1 := by omega
      rw [e1, e2, pow_succ]; ring
    · have e1 : (ℓ - j) + (j - ℓ) = (j - (ℓ + 1)) + 1 := by omega
      have e2 : (ℓ + 1 - j) + (j - (ℓ + 1)) = j - (ℓ + 1) := by omega
      rw [e1, e2, pow_succ]; ring
  have hg0 : ∀ ℓ, ℓ ≤ m → g ℓ = 0 := by
    intro ℓ hℓ
    rcases Nat.lt_or_ge ℓ m with hlt | hge
    · have h1 := hfg ℓ
      have h2 : f ℓ = 0 := h ℓ hℓ
      have h3 : f (ℓ + 1) = 0 := h (ℓ + 1) hlt
      rw [h2, h3, mul_zero, sub_zero] at h1
      rcases mul_eq_zero.1 h1.symm with h4 | h4
      · exact absurd (by linarith : w ^ 2 = 1) hw1
      · exact h4
    · have hℓm : ℓ = m := le_antisymm hℓ hge
      have h2 : f ℓ = 0 := h ℓ hℓ
      rw [← h2]
      simp only [hf, hg]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.1 hj
      rw [if_pos (by omega)]
      have e1 : (ℓ - j) + (j - ℓ) = ℓ - j := by omega
      rw [e1]
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have h1 := hg0 j hj
    simp only [hg] at h1
    rw [sum_eq_single j] at h1
    · simpa using h1
    · intro i hi hij
      split_ifs with hle
      · rw [ih i (by omega) (by omega), mul_zero]
      · rfl
    · intro hnot
      exact absurd (mem_range.2 (by omega)) hnot

/-- The window matrix. -/
noncomputable def windowMatrix (w : ℝ) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun ℓ j => w ^ (((ℓ : ℕ) - (j : ℕ)) + ((j : ℕ) - (ℓ : ℕ))) * w⁻¹ ^ (j : ℕ)

theorem windowMatrix_det_ne_zero {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (m : ℕ) :
    (windowMatrix w m).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set c : ℕ → ℝ := fun j => if hj : j < m + 1 then w⁻¹ ^ j * v ⟨j, hj⟩ else 0 with hc
  have hw2 : w ^ 2 ≠ 1 := by nlinarith
  have h := toeplitz_injective hw2 m c (fun ℓ hℓ => by
    have h1 := congrFun hMv ⟨ℓ, by omega⟩
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
    rw [← h1, ← Fin.sum_univ_eq_sum_range (fun j => w ^ ((ℓ - j) + (j - ℓ)) * c j)]
    refine sum_congr rfl fun j _ => ?_
    simp only [hc, windowMatrix, Matrix.of_apply]
    rw [dif_pos j.2]
    ring)
  apply hv
  ext j
  have h2 := h j (by have := j.2; omega)
  simp only [hc] at h2
  rw [dif_pos j.2] at h2
  have h3 : w⁻¹ ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (inv_ne_zero hw0.ne')
  exact (mul_eq_zero.1 h2).resolve_left h3

theorem tendsto_mulVec {ι : Type*} [Fintype ι] (P : ℕ → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ)
    (v : ℕ → ι → ℝ) (u : ι → ℝ) (hP : Tendsto P atTop (𝓝 Q)) (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun i => (P i).mulVec (v i)) atTop (𝓝 (Q.mulVec u)) := by
  rw [tendsto_pi_nhds]
  intro k
  simp only [Matrix.mulVec, dotProduct]
  refine tendsto_finsetSum _ fun j _ => ?_
  exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hP k) j).mul (tendsto_pi_nhds.1 hv j)

/-- Solutions of convergent linear systems with a nonsingular limit converge. -/
theorem tendsto_of_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (Mi : ℕ → Matrix ι ι ℝ)
    (M : Matrix ι ι ℝ) (a : ℕ → ι → ℝ) (b : ι → ℝ) (hM : Tendsto Mi atTop (𝓝 M))
    (hdet : M.det ≠ 0)
    (hb : Tendsto (fun i => (Mi i).mulVec (a i)) atTop (𝓝 (M.mulVec b))) :
    Tendsto a atTop (𝓝 b) := by
  have h1 : Tendsto (fun i => (Mi i).det) atTop (𝓝 M.det) :=
    (continuous_id.matrix_det.tendsto M).comp hM
  have h2 : Tendsto (fun i => (Mi i).adjugate) atTop (𝓝 M.adjugate) :=
    (continuous_id.matrix_adjugate.tendsto M).comp hM
  have h3 : Tendsto (fun i => (Mi i).adjugate.mulVec ((Mi i).mulVec (a i))) atTop
      (𝓝 (M.adjugate.mulVec (M.mulVec b))) := tendsto_mulVec _ _ _ _ h2 hb
  have e : ∀ (P : Matrix ι ι ℝ) (v : ι → ℝ), P.adjugate.mulVec (P.mulVec v) = P.det • v := by
    intro P v
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [e] at h3
  have h4 : Tendsto (fun i => ((Mi i).det)⁻¹ • ((Mi i).det • a i)) atTop
      (𝓝 ((M.det)⁻¹ • (M.det • b))) := (h1.inv₀ hdet).smul h3
  rw [smul_smul, inv_mul_cancel₀ hdet, one_smul] at h4
  refine h4.congr' ?_
  filter_upwards [h1.eventually_ne hdet] with i hi
  rw [smul_smul, inv_mul_cancel₀ hi, one_smul]

end AndersonCeiling
