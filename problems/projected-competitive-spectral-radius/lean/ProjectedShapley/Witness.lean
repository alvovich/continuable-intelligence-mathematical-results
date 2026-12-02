import ProjectedShapley.MatrixGame
import Mathlib.LinearAlgebra.Matrix.Notation

open scoped Matrix

namespace ProjectedShapley

/-- The normalized positive row with first coordinate p. -/
def binaryRow (p : ℝ) (h0 : 0 < p) (h1 : p < 1) : PositiveRow (Fin 2) :=
  ⟨![p, 1 - p], by
      intro i
      fin_cases i
      · exact h0
      · exact sub_pos.mpr h1,
    by simp [mass, Fin.sum_univ_two]⟩

theorem hilbert_fin_two (x y : PositiveRow (Fin 2)) :
    hilbert x y =
      |Real.log (x.val 0 / x.val 1) - Real.log (y.val 0 / y.val 1)| := by
  have hmax (u v : PositiveRow (Fin 2)) :
      ratioMax u v = max (u.val 0 / v.val 0) (u.val 1 / v.val 1) := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (Finset.le_sup' (fun i => u.val i / v.val i) (Finset.mem_univ 0))
        (Finset.le_sup' (fun i => u.val i / v.val i) (Finset.mem_univ 1))
  have hx0 := x.property.1 (0 : Fin 2)
  have hx1 := x.property.1 (1 : Fin 2)
  have hy0 := y.property.1 (0 : Fin 2)
  have hy1 := y.property.1 (1 : Fin 2)
  unfold hilbert funk
  rw [hmax, hmax]
  by_cases h : x.val 1 / y.val 1 ≤ x.val 0 / y.val 0
  · have hc := (div_le_div_iff₀ hy1 hy0).mp h
    have hr : y.val 0 / x.val 0 ≤ y.val 1 / x.val 1 :=
      (div_le_div_iff₀ hx0 hx1).mpr (by nlinarith)
    rw [max_eq_left h, max_eq_right hr]
    have ho : y.val 0 / y.val 1 ≤ x.val 0 / x.val 1 :=
      (div_le_div_iff₀ hy1 hx1).mpr (by nlinarith)
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (div_pos hy0 hy1) ho))]
    rw [Real.log_div hx0.ne' hy0.ne', Real.log_div hy1.ne' hx1.ne',
      Real.log_div hx0.ne' hx1.ne', Real.log_div hy0.ne' hy1.ne']
    ring
  · have h := (not_le.mp h).le
    have hc := (div_le_div_iff₀ hy0 hy1).mp h
    have hr : y.val 1 / x.val 1 ≤ y.val 0 / x.val 0 :=
      (div_le_div_iff₀ hx1 hx0).mpr (by nlinarith)
    rw [max_eq_right h, max_eq_left hr]
    have ho : x.val 0 / x.val 1 ≤ y.val 0 / y.val 1 :=
      (div_le_div_iff₀ hx1 hy1).mpr (by nlinarith)
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (div_pos hx0 hx1) ho))]
    rw [Real.log_div hx1.ne' hy1.ne', Real.log_div hy0.ne' hx0.ne',
      Real.log_div hx0.ne' hx1.ne', Real.log_div hy0.ne' hy1.ne']
    ring

/-- Matrix used by both players in the two-state fixture. -/
def witnessFactor : Matrix (Fin 2) (Fin 2) ℝ := !![10, 1; 1, 11]

def witnessProduct : Matrix (Fin 2) (Fin 2) ℝ := !![101, 21; 21, 122]

theorem witnessFactor_pos (i j : Fin 2) : 0 < witnessFactor i j := by
  fin_cases i <;> fin_cases j <;> norm_num [witnessFactor]

theorem witnessFactor_sq : witnessFactor * witnessFactor = witnessProduct := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, witnessFactor, witnessProduct, Fin.sum_univ_two]

theorem witnessProduct_pos (i j : Fin 2) : 0 < witnessProduct i j := by
  rw [← witnessFactor_sq]
  exact positive_mul _ _ witnessFactor_pos witnessFactor_pos i j

theorem witness_row_product (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    (binaryRow p h0 h1).val ᵥ* (witnessFactor * witnessFactor) =
      ![21 + 80 * p, 122 - 101 * p] := by
  rw [witnessFactor_sq]
  funext i
  fin_cases i <;>
    simp [Matrix.vecMul, dotProduct, binaryRow, witnessProduct, Fin.sum_univ_two] <;> ring

theorem witness_mass (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    mass ((binaryRow p h0 h1).val ᵥ* (witnessFactor * witnessFactor)) = 143 - 21 * p := by
  rw [witness_row_product]
  simp [mass, Fin.sum_univ_two]
  ring

theorem witness_interval_invariant (p : ℝ) (hlo : 1 / 3 ≤ p) (hhi : p ≤ 2 / 3) :
    1 / 3 ≤ (21 + 80 * p) / (143 - 21 * p) ∧
    (21 + 80 * p) / (143 - 21 * p) ≤ 2 / 3 := by
  have hd : 0 < 143 - 21 * p := by linarith
  exact ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩

noncomputable def logOdds (x : PositiveRow (Fin 2)) : ℝ :=
  Real.log (x.val 0 / x.val 1)

theorem hilbert_logOdds (x y : PositiveRow (Fin 2)) :
    hilbert x y = |logOdds x - logOdds y| := hilbert_fin_two x y

theorem closer_left {x a b : ℝ} (hab : a < b) (hx : 2 * x < a + b) :
    |x - a| < |x - b| := by
  rw [abs_lt]
  have hxb : x < b := by linarith
  rw [abs_of_neg (sub_neg.mpr hxb)]
  constructor <;> linarith

theorem closer_right {x a b : ℝ} (hab : a < b) (hx : a + b < 2 * x) :
    |x - b| < |x - a| := by
  have hxa : a < x := by linarith
  rw [abs_of_pos (sub_pos.mpr hxa), abs_lt]
  constructor <;> linarith

noncomputable def witnessGrid (j : Bool) : PositiveRow (Fin 2) :=
  binaryRow (if j then 2 / 3 else 1 / 3) (by cases j <;> norm_num) (by cases j <;> norm_num)

noncomputable def witnessNext (j : Bool) : PositiveRow (Fin 2) :=
  normalizedRow (witnessGrid j) witnessProduct witnessProduct_pos

theorem witness_logOdds_grid :
    logOdds (witnessGrid false) = -Real.log 2 ∧ logOdds (witnessGrid true) = Real.log 2 := by
  have h0 : (witnessGrid false).val 0 / (witnessGrid false).val 1 = 2⁻¹ := by
    norm_num [witnessGrid, binaryRow]
  have h1 : (witnessGrid true).val 0 / (witnessGrid true).val 1 = 2 := by
    norm_num [witnessGrid, binaryRow]
  simp only [logOdds, h0, h1, Real.log_inv, and_self]

theorem witness_next_odds :
    (witnessNext false).val 0 / (witnessNext false).val 1 = 143 / 265 ∧
    (witnessNext true).val 0 / (witnessNext true).val 1 = 223 / 164 := by
  constructor <;>
    norm_num [witnessNext, normalizedRow, witnessGrid, binaryRow, Matrix.vecMul,
      dotProduct, witnessProduct, mass, Fin.sum_univ_two]

theorem witness_rounds_to_self (j : Bool) :
    hilbert (witnessNext j) (witnessGrid j) <
      hilbert (witnessNext j) (witnessGrid (!j)) := by
  have hgrid := witness_logOdds_grid
  have horder : logOdds (witnessGrid false) < logOdds (witnessGrid true) := by
    rw [hgrid.1, hgrid.2]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hmid : logOdds (witnessGrid false) + logOdds (witnessGrid true) = 0 := by
    rw [hgrid.1, hgrid.2]
    ring
  simp only [hilbert_logOdds]
  cases j
  · simp only [Bool.not_false]
    apply closer_left horder
    have h : logOdds (witnessNext false) < 0 := by
      change Real.log ((witnessNext false).val 0 / (witnessNext false).val 1) < 0
      rw [witness_next_odds.1]
      exact Real.log_neg (by norm_num) (by norm_num)
    linarith
  · simp only [Bool.not_true]
    apply closer_right horder
    have h : 0 < logOdds (witnessNext true) := by
      change 0 < Real.log ((witnessNext true).val 0 / (witnessNext true).val 1)
      rw [witness_next_odds.2]
      exact Real.log_pos (by norm_num)
    linarith

/-- A nearest selector for the exact two-point Hilbert grid. -/
noncomputable def witnessRound (x : PositiveRow (Fin 2)) : Bool :=
  if hilbert x (witnessGrid false) ≤ hilbert x (witnessGrid true) then false else true

theorem witness_round (j : Bool) : witnessRound (witnessNext j) = j := by
  cases j
  · have h' := witness_rounds_to_self false
    simp only [Bool.not_false] at h'
    exact if_pos h'.le
  · have h' := witness_rounds_to_self true
    simp only [Bool.not_true] at h'
    exact if_neg (not_le.mpr h')

noncomputable def witnessReward (x : PositiveRow (Fin 2)) (_ _ : Unit) : ℝ :=
  Real.log (mass (x.val ᵥ* (witnessFactor * witnessFactor)))

noncomputable def witnessGame (w : Bool → ℝ) : Bool → ℝ :=
  projected ({()} : Finset Unit) ({()} : Finset Unit)
    (Finset.singleton_nonempty ()) (Finset.singleton_nonempty ())
    witnessReward (fun x _ _ => normalizedRow x witnessProduct witnessProduct_pos)
    witnessGrid witnessRound w

theorem witness_rewards (j : Bool) :
    witnessReward (witnessGrid j) () () = if j then Real.log 129 else Real.log 136 := by
  cases j <;> simp [witnessReward, witnessGrid, witness_mass] <;> norm_num

theorem witness_game_apply (w : Bool → ℝ) (j : Bool) :
    witnessGame w j = (if j then Real.log 129 else Real.log 136) + w j := by
  simp only [witnessGame, projected, shapley, orderedValue, Finset.inf'_singleton,
    Finset.sup'_singleton]
  change witnessReward (witnessGrid j) () () + w (witnessRound (witnessNext j)) = _
  rw [witness_round, witness_rewards]

theorem witness_no_scalar_eigenpair : ¬ ∃ (rho : ℝ) (w : Bool → ℝ),
    ∀ j, witnessGame w j = w j + rho := by
  rintro ⟨rho, w, h⟩
  have hfalse := h false
  have htrue := h true
  rw [witness_game_apply] at hfalse htrue
  simp only [Bool.false_eq_true, ↓reduceIte] at hfalse htrue
  have hlog : Real.log 129 < Real.log 136 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

theorem witness_exact_slopes (n : ℕ) (hn : 0 < n) (j : Bool) :
    (witnessGame^[n]) 0 j / (n : ℝ) = if j then Real.log 129 else Real.log 136 := by
  let c := if j then Real.log 129 else Real.log 136
  have h : ∀ k : ℕ, (witnessGame^[k]) 0 j = (k : ℝ) * c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', witness_game_apply, ih, Nat.cast_succ]
      change c + (k : ℝ) * c = (↑k + 1) * c
      ring
  rw [h]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  exact mul_div_cancel_left₀ c hnR

end ProjectedShapley
