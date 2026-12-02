import WignerDilation.OperatorProofs.FockSquareNorm

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open scoped InnerProductSpace

variable {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]

/-- At an intact contour pair both consecutive letters use the same coordinate.
At a singleton the letter can be any coordinate. A true flag is an intact pair. -/
noncomputable def contourBlock (ι : Type*) [DecidableEq ι] [Fintype ι] (pair : Bool) :
    FockOperator ι :=
  if pair then ∑ i : ι, semicircular i * semicircular i else ∑ i : ι, semicircular i

private theorem norm_contourBlock_true :
    ‖contourBlock ι true‖ = (1 + Real.sqrt (Fintype.card ι)) ^ 2 := by
  change ‖∑ i : ι, semicircular i * semicircular i‖ = _
  rw [← semicircular_squareSum_norm, Real.sq_sqrt (norm_nonneg _)]

private theorem norm_contourBlock_false :
    ‖contourBlock ι false‖ = 2 * Real.sqrt (Fintype.card ι) :=
  semicircular_sum_norm

private theorem norm_prod_contour_blocks (w : List Bool) :
    ‖(w.map (contourBlock ι)).prod‖ ≤
      (1 + Real.sqrt (Fintype.card ι)) ^ (2 * w.count true) *
        (2 * Real.sqrt (Fintype.card ι)) ^ w.count false := by
  induction w with
  | nil =>
    simpa [ContinuousLinearMap.one_def] using
      (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := WordFock ι))
  | cons b w ih =>
    rw [List.map_cons, List.prod_cons]
    refine (norm_mul_le _ _).trans ?_
    cases b with
    | false =>
      rw [norm_contourBlock_false]
      have e : (false :: w).count true = w.count true := by simp
      have e' : (false :: w).count false = w.count false + 1 := by simp
      rw [e, e', pow_succ]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (by ring)
    | true =>
      rw [norm_contourBlock_true]
      have e : (true :: w).count true = w.count true + 1 := by simp
      have e' : (true :: w).count false = w.count false := by simp
      rw [e, e', mul_add, mul_one, pow_add]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (by ring)

/-- Sharp word bound for the vacuum coefficient corresponding to a fixed intact-pair pattern. -/
theorem vacuum_contour_block_word_le (w : List Bool) :
    ‖⟪(vacuumVector : WordFock ι), (w.map (contourBlock ι)).prod vacuumVector⟫_ℂ‖ ≤
      (1 + Real.sqrt (Fintype.card ι)) ^ (2 * w.count true) *
        (2 * Real.sqrt (Fintype.card ι)) ^ w.count false := by
  calc
    _ ≤ ‖(vacuumVector : WordFock ι)‖ * ‖(w.map (contourBlock ι)).prod vacuumVector‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖(w.map (contourBlock ι)).prod‖ := by
      rw [norm_vacuumVector, one_mul]
      simpa only [norm_vacuumVector, mul_one] using
        (w.map (contourBlock ι)).prod.le_opNorm vacuumVector
    _ ≤ _ := norm_prod_contour_blocks w

end WignerDilation.OperatorProofs
