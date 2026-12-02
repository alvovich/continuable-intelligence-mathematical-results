import SharpSDPRegularizer.Attainment
import Mathlib.Tactic.FieldSimp

/-!
# Positive-radius nonattainment

One component of the datum is orthogonal to the observation range and consumes
all of the uncertainty budget.
-/

namespace SharpSDPRegularizer

/-- The Euclidean plane used by the nonattainment example. -/
abbrev Plane := WithLp 2 (ℝ × ℝ)

/-- The identity model map and identity target. -/
abbrev planeIdentity : Plane →L[ℝ] Plane := ContinuousLinearMap.id ℝ Plane

/-- Read the first coordinate and set the second coordinate to zero. -/
noncomputable def planeObservation : Plane →L[ℝ] Plane :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ ℝ ℝ).prod 0)

private theorem plane_gram (c d : ℝ) (x : Plane) :
    c * ‖planeIdentity x‖ ^ 2 + d * ‖planeObservation x‖ ^ 2 =
      (c + d) * x.fst ^ 2 + c * x.snd ^ 2 := by
  simp [planeObservation, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  ring

private theorem plane_dom (c d : ℝ) :
    Dominates planeIdentity planeObservation planeIdentity c d ↔ 1 ≤ c ∧ 0 ≤ d := by
  constructor
  · intro h
    have hh := h.2.2 (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))
    rw [plane_gram] at hh
    simpa [WithLp.prod_norm_sq_eq_of_L2] using And.intro hh h.2.1
  · rintro ⟨hc, hd⟩
    refine ⟨zero_le_one.trans hc, hd, fun x => ?_⟩
    rw [plane_gram]
    simp only [ContinuousLinearMap.id_apply, WithLp.prod_norm_sq_eq_of_L2,
      Real.norm_eq_abs, sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg x.fst),
      mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg x.snd), mul_nonneg hd (sq_nonneg x.fst)]

private theorem plane_cost (b c d : ℝ) (x : Plane) :
    weighted (residual planeIdentity 0) (residual planeObservation (WithLp.toLp 2 (b, (1 : ℝ))))
      c d x = c * (x.fst ^ 2 + x.snd ^ 2) + d * ((x.fst - b) ^ 2 + 1) := by
  simp [weighted, residual, planeObservation, WithLp.prod_norm_sq_eq_of_L2,
    Real.norm_eq_abs, sq_abs]

private theorem plane_square (b c d x z : ℝ) (hs : 0 < c + d) :
    c * (x ^ 2 + z ^ 2) + d * ((x - b) ^ 2 + 1) = d + c * d * b ^ 2 / (c + d) +
      (c + d) * (x - d * b / (c + d)) ^ 2 + c * z ^ 2 := by
  field_simp [hs.ne']
  ring

private theorem plane_min (b c d : ℝ) (hc : 1 ≤ c) (hd : 0 ≤ d) :
    minimum (residual planeIdentity 0) (residual planeObservation (WithLp.toLp 2 (b, (1 : ℝ))))
      c d = d + c * d * b ^ 2 / (c + d) := by
  have hs : 0 < c + d := by linarith
  let x : Plane := WithLp.toLp 2 (d * b / (c + d), 0)
  have hx : Minimizer (residual planeIdentity 0)
      (residual planeObservation (WithLp.toLp 2 (b, (1 : ℝ)))) c d x := by
    intro z
    rw [plane_cost, plane_cost, plane_square b c d _ _ hs, plane_square b c d _ _ hs]
    simp only [x, WithLp.toLp_fst, WithLp.toLp_snd, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero]
    linarith [mul_nonneg hs.le (sq_nonneg (z.fst - d * b / (c + d))),
      mul_nonneg (zero_le_one.trans hc) (sq_nonneg z.snd)]
  rw [minimum_eq_of_minimizer hx, plane_cost, plane_square b c d _ _ hs]
  simp [x]

private theorem plane_objective (b c d : ℝ) (hc : 1 ≤ c) (hd : 0 ≤ d) :
    objective (residual planeIdentity 0) (residual planeObservation (WithLp.toLp 2 (b, (1 : ℝ))))
      1 1 c d = c * (1 - b ^ 2) + c ^ 2 * b ^ 2 / (c + d) := by
  have hs : 0 < c + d := by linarith
  rw [objective, plane_min b c d hc hd]
  field_simp [hs.ne']
  ring

/-- The fiber is a vertical interval whose minimax radius is positive for `0 < b < 1`. -/
theorem plane_fiber {b : ℝ} (hb : 0 < b) (hb₁ : b < 1) :
    Fiber planeIdentity planeObservation (WithLp.toLp 2 (b, (1 : ℝ))) 1 1 =
      {x : Plane | x.fst = b ∧ |x.snd| ≤ Real.sqrt (1 - b ^ 2)} := by
  ext x
  have hr : 0 ≤ 1 - b ^ 2 := by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hb₁.le)]
  change (‖x - 0‖ ^ 2 ≤ 1 ∧ ‖planeObservation x - WithLp.toLp 2 (b, (1 : ℝ))‖ ^ 2 ≤ 1) ↔ _
  change (‖x - 0‖ ^ 2 ≤ 1 ∧
    ‖WithLp.toLp 2 (x.fst, (0 : ℝ)) - WithLp.toLp 2 (b, (1 : ℝ))‖ ^ 2 ≤ 1) ↔ _
  simp only [sub_zero, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd,
    WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hmodel, hdata⟩
    have hx : x.fst = b := by nlinarith
    refine ⟨hx, (Real.le_sqrt (abs_nonneg _) hr).2 ?_⟩
    rw [sq_abs]
    rw [hx] at hmodel
    linarith
  · rintro ⟨hx, hx'⟩
    have h := (Real.le_sqrt (abs_nonneg _) hr).1 hx'
    rw [sq_abs] at h
    rw [hx]
    constructor <;> nlinarith

/-- The fiber in the nonattainment example has strictly positive minimax radius. -/
theorem plane_positive_radius {b : ℝ} (hb : 0 < b) (hb₁ : b < 1) :
    0 < minimaxRadius planeIdentity
      (Fiber planeIdentity planeObservation (WithLp.toLp 2 (b, (1 : ℝ))) 1 1) := by
  let s := Real.sqrt (1 - b ^ 2)
  let K := Fiber planeIdentity planeObservation (WithLp.toLp 2 (b, (1 : ℝ))) 1 1
  let x : Plane := WithLp.toLp 2 (b, -s)
  let y : Plane := WithLp.toLp 2 (b, s)
  have hs : 0 < s := Real.sqrt_pos.2 (by
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hb₁.le)])
  have hx : x ∈ K := by
    dsimp [K]
    rw [plane_fiber hb hb₁]
    change b = b ∧ |-s| ≤ s
    exact ⟨rfl, by rw [abs_neg, abs_of_pos hs]⟩
  have hy : y ∈ K := by
    dsimp [K]
    rw [plane_fiber hb hb₁]
    change b = b ∧ |s| ≤ s
    exact ⟨rfl, by rw [abs_of_pos hs]⟩
  have hK : IsCompact K := compact_residual_pair planeIdentity planeObservation 0
    (WithLp.toLp 2 (b, (1 : ℝ))) (fun _ _ h => congrArg Prod.fst h) 1 1
  have hdist : ‖x - y‖ = 2 * s := by
    have hnorm := WithLp.prod_norm_sq_eq_of_L2 (x - y)
    simp [x, y, Real.norm_eq_abs, sq_abs] at hnorm
    nlinarith [norm_nonneg (x - y), sq_nonneg (‖x - y‖ - 2 * s)]
  apply hs.trans_le
  unfold minimaxRadius
  apply le_ciInf
  intro z
  have hB : BddAbove ((fun w => ‖planeIdentity w - z‖) '' K) :=
    (hK.image (by fun_prop)).bddAbove
  have hxl : ‖x - z‖ ≤ localError planeIdentity K z := le_csSup hB ⟨x, hx, rfl⟩
  have hyl : ‖y - z‖ ≤ localError planeIdentity K z := le_csSup hB ⟨y, hy, rfl⟩
  have hd := dist_triangle x z y
  rw [dist_eq_norm, dist_eq_norm, dist_comm z y, dist_eq_norm, hdist] at hd
  linarith

/-- Every feasible SDP value is strictly above the infimum, and values approach it from above. -/
theorem plane_nonattainment {b : ℝ} (hb : 0 < b) (hb₁ : b < 1) :
    (∀ c d t, Dominates planeIdentity planeObservation planeIdentity c d →
      Block planeIdentity planeObservation (WithLp.toLp 2 (b, (1 : ℝ))) c d t →
      1 - b ^ 2 < blockObjective (WithLp.toLp 2 (b, (1 : ℝ))) 1 1 c d t) ∧
    (∀ δ > 0, ∃ c d t, Dominates planeIdentity planeObservation planeIdentity c d ∧
      Block planeIdentity planeObservation (WithLp.toLp 2 (b, (1 : ℝ))) c d t ∧
      blockObjective (WithLp.toLp 2 (b, (1 : ℝ))) 1 1 c d t < 1 - b ^ 2 + δ) := by
  let y := WithLp.toLp 2 (b, (1 : ℝ))
  have hb₂ : 0 < b ^ 2 := sq_pos_of_pos hb
  have hr : 0 ≤ 1 - b ^ 2 := by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hb₁.le)]
  constructor
  · intro c d t hD hB
    obtain ⟨hc, hd⟩ := (plane_dom c d).1 hD
    have hs : 0 < c + d := by linarith
    obtain ⟨x, hx⟩ := leastSquares_attains planeIdentity planeObservation 0 y hD.1 hd
    have h := (block_iff planeIdentity planeObservation y hD.1 hd hx).1 hB
    have hobj := plane_objective b c d hc hd
    have hlt : 0 < c ^ 2 * b ^ 2 / (c + d) := by positivity
    have hm := mul_nonneg (sub_nonneg.mpr hc) hr
    unfold objective at hobj
    change 1 - b ^ 2 < c * 1 + d * 1 - d * ‖y‖ ^ 2 + t
    change c * 1 + d * 1 - minimum (residual planeIdentity 0)
      (residual planeObservation y) c d = _ at hobj
    nlinarith
  · intro δ hδ
    let d := b ^ 2 / δ
    have hd : 0 ≤ d := by positivity
    have hD := (plane_dom 1 d).2 ⟨le_rfl, hd⟩
    obtain ⟨x, hx⟩ :=
      leastSquares_attains planeIdentity planeObservation 0 y (c := 1) (by norm_num) hd
    let t := d * ‖y‖ ^ 2 - minimum (residual planeIdentity 0) (residual planeObservation y) 1 d
    refine ⟨1, d, t, hD,
      (block_iff planeIdentity planeObservation y (by norm_num) hd hx).2 le_rfl, ?_⟩
    have hpos : 0 < 1 + d := by positivity
    have hδ' : δ * d = b ^ 2 := by dsimp [d]; field_simp
    have hlt : b ^ 2 / (1 + d) < δ := (div_lt_iff₀ hpos).2 (by nlinarith)
    have hobj := plane_objective b 1 d le_rfl hd
    change 1 * 1 + d * 1 - d * ‖y‖ ^ 2 + t < _
    unfold objective at hobj
    change 1 * 1 + d * 1 - minimum (residual planeIdentity 0)
      (residual planeObservation y) 1 d = _ at hobj
    dsimp only [t]
    norm_num at hobj
    linarith

end SharpSDPRegularizer
