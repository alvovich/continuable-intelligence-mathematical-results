import PositiveRealizationOrder.Spectral

/-! # Companion and circulant witnesses -/

open Matrix
open scoped BigOperators

namespace PositiveRealizationOrder

def companion4 (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, r ^ 4;
     1, 0, 0, r ^ 2 * (1 - r ^ 2);
     0, 1, 0, 0;
     0, 0, 1, 1 - r ^ 2]

def firstBasis (n : ℕ) : Fin (n + 1) → ℝ :=
  Pi.single 0 1

theorem companion4_nonneg {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    EntryNonneg (companion4 r) := by
  have hr₂ : 0 ≤ 1 - r ^ 2 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr₁)]
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [companion4, cons_val_two, cons_val_three]
  · positivity
  · exact mul_nonneg (sq_nonneg r) hr₂
  · simpa [abs_of_nonneg hr] using hr₁

private theorem companion4_poly (r : ℝ) :
    companion4 r ^ 4 = (1 - r ^ 2) • companion4 r ^ 3 +
      (r ^ 2 * (1 - r ^ 2)) • companion4 r + r ^ 4 • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [companion4, pow_succ, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four,
      cons_val_two, cons_val_three] <;>
    ring

theorem companion4_realizes {r : ℝ} {h : ℕ → ℝ} (hh : Rec3 r h) :
    Realizes h (companion4 r) (firstBasis 3) (fun i => h i.val) := by
  apply rec4_unique (moment_rec4_of_matrix _ _ (companion4_poly r)) (rec4_of_rec3 hh)
  all_goals
    norm_num [moment, firstBasis, companion4, pow_succ, Matrix.mul_apply, Matrix.one_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.single_apply, cons_val_two,
      cons_val_three]

theorem positive_order_four {r : ℝ} {h : ℕ → ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hh : Rec3 r h) (h0 : ∀ i : Fin 4, 0 ≤ h i.val) : HasPositiveOrder h 4 := by
  refine ⟨companion4 r, firstBasis 3, fun i => h i.val, companion4_nonneg hr hr₁,
    ?_, h0, companion4_realizes hh⟩
  intro i
  simp [firstBasis, Pi.single_apply]
  split <;> norm_num

noncomputable def circulant (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 3, 1 / 3 - s, 1 / 3 + s;
     1 / 3 + s, 1 / 3, 1 / 3 - s;
     1 / 3 - s, 1 / 3 + s, 1 / 3]

theorem circulant_nonneg {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1 / 3) :
    EntryNonneg (circulant s) := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [circulant, cons_val_two] <;> linarith

theorem circulant_poly (s : ℝ) :
    circulant s ^ 3 = circulant s ^ 2 - (3 * s ^ 2) • circulant s +
      (3 * s ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [circulant, pow_succ, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three,
      cons_val_two] <;>
    ring

theorem cosine_circulant_realizes {r s : ℝ} (hrs : r ^ 2 = 3 * s ^ 2) :
    Realizes (signal r 1 (1 / 4) 0) (circulant s) (firstBasis 2) ![5 / 4, 7 / 8, 7 / 8] := by
  have hm := circulant_poly s
  rw [← hrs] at hm
  obtain ⟨h0, h1, h2, _, _⟩ := signal_initial r 1 (1 / 4) 0
  apply rec3_unique (moment_rec3_of_matrix _ _ hm) (signal_rec3 r 1 (1 / 4) 0)
  · rw [h0]
    norm_num [moment, firstBasis, dotProduct, Matrix.one_apply, Fin.sum_univ_three,
      Pi.single_apply, cons_val_two]
  · rw [h1]
    norm_num [moment, circulant, firstBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Pi.single_apply, cons_val_two]
    ring
  · rw [h2, hrs]
    norm_num [moment, circulant, firstBasis, pow_succ, Matrix.mul_apply, Matrix.one_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply, cons_val_two]
    ring

theorem cosine_positive_order_three {r : ℝ} (hr : 0 ≤ r) (hrs : r ^ 2 ≤ 1 / 3) :
    HasPositiveOrder (signal r 1 (1 / 4) 0) 3 := by
  let s := r / Real.sqrt 3
  have hs₀ : 0 ≤ s := by dsimp [s]; positivity
  have hroot : 0 < Real.sqrt 3 := by positivity
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_eq : r ^ 2 = 3 * s ^ 2 := by
    dsimp [s]
    rw [div_pow, hsq]
    ring
  have hs₁ : s ≤ 1 / 3 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < s + 1 / 3 by linarith)]
  refine ⟨circulant s, firstBasis 2, ![5 / 4, 7 / 8, 7 / 8],
    circulant_nonneg hs₀ hs₁, ?_, ?_, cosine_circulant_realizes hs_eq⟩
  · intro i
    simp [firstBasis, Pi.single_apply]
    split <;> norm_num
  · intro i
    fin_cases i <;> norm_num

noncomputable def boundaryMoments (h : ℕ → ℝ) : Fin 3 → ℝ :=
  ![h 0, (3 * h 1 - h 0) / 2, (9 * h 2 - 6 * h 1 + h 0) / 4]

theorem boundary_realizes {r : ℝ} {h : ℕ → ℝ} (hr : r ^ 2 = 1 / 3)
    (hh : Rec3 r h) : Realizes h (circulant (1 / 3)) (firstBasis 2) (boundaryMoments h) := by
  have heq : r ^ 2 = 3 * (1 / 3 : ℝ) ^ 2 := by rw [hr]; norm_num
  have hm := circulant_poly (1 / 3)
  rw [← heq] at hm
  apply rec3_unique (moment_rec3_of_matrix _ _ hm) hh
  all_goals
    norm_num [moment, circulant, firstBasis, pow_succ, Matrix.mul_apply, Matrix.one_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply, boundaryMoments,
      cons_val_two] <;> ring

theorem boundary_moments_necessary {r : ℝ} {h : ℕ → ℝ} (hr : r ^ 2 = 1 / 3)
    (hh : Rec3 r h) (hd : (hankel h 3 3).det ≠ 0) (hp : HasPositiveOrder h 3) :
    ∀ i, 0 ≤ boundaryMoments h i := by
  obtain ⟨A, b, c, hA, hb, hc, hm⟩ := hp
  obtain ⟨ht, hs, _⟩ := forced_spectral_data hh hd hm
  have hdg := boundary_diagonal hA ht (by rw [hs, hr]; norm_num)
  let P : Matrix (Fin 3) (Fin 3) ℝ := (3 / 2 : ℝ) • A - (1 / 2 : ℝ) • 1
  have hP : EntryNonneg P := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp [P, hdg]
      norm_num
    · simpa [P, Matrix.one_apply_ne hij] using
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (hA i j)
  have hmoment (k : ℕ) : 0 ≤ moment P b c k := by
    unfold moment Matrix.mulVec dotProduct
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i)
      (Finset.sum_nonneg fun j _ => mul_nonneg (nonneg_pow hP k i j) (hb j))
  have heq0 : moment P b c 0 = boundaryMoments h 0 := by
    change moment P b c 0 = h 0
    rw [← hm 0]
    simp [moment]
  have heq1 : moment P b c 1 = boundaryMoments h 1 := by
    rw [show boundaryMoments h 1 = (3 * h 1 - h 0) / 2 by rfl, ← hm 1, ← hm 0]
    simp [moment, P, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
    ring
  have hP2 : P ^ 2 = (9 / 4 : ℝ) • A ^ 2 - (3 / 2 : ℝ) • A + (1 / 4 : ℝ) • 1 := by
    dsimp [P]
    simp [pow_two, sub_mul, mul_sub]
    module
  have heq2 : moment P b c 2 = boundaryMoments h 2 := by
    rw [show boundaryMoments h 2 = (9 * h 2 - 6 * h 1 + h 0) / 4 by rfl,
      ← hm 2, ← hm 1, ← hm 0]
    simp [moment, hP2, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul]
    ring
  intro i
  fin_cases i
  · exact heq0 ▸ hmoment 0
  · exact heq1 ▸ hmoment 1
  · exact heq2 ▸ hmoment 2

theorem boundary_order_three_iff {r : ℝ} {h : ℕ → ℝ} (hr : r ^ 2 = 1 / 3)
    (hh : Rec3 r h) (hd : (hankel h 3 3).det ≠ 0) :
    HasPositiveOrder h 3 ↔ ∀ i, 0 ≤ boundaryMoments h i := by
  refine ⟨boundary_moments_necessary hr hh hd, fun hm => ?_⟩
  refine ⟨circulant (1 / 3), firstBasis 2, boundaryMoments h,
    circulant_nonneg (by norm_num) le_rfl, ?_, hm, boundary_realizes hr hh⟩
  intro i
  simp [firstBasis, Pi.single_apply]
  split <;> norm_num

end PositiveRealizationOrder
