import ProjectedShapley.Witness
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Instances.Real.Lemmas

open scoped Matrix

namespace ProjectedShapley

/-- The same strictly positive factor is used at every mesh size. -/
def fineFactor : Matrix (Fin 2) (Fin 2) ℝ := !![3, 2; 1, 2]

def fineProduct : Matrix (Fin 2) (Fin 2) ℝ := !![11, 10; 5, 6]

theorem fineFactor_pos (i j : Fin 2) : 0 < fineFactor i j := by
  fin_cases i <;> fin_cases j <;> norm_num [fineFactor]

theorem fineFactor_sq : fineFactor * fineFactor = fineProduct := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, fineFactor, fineProduct, Fin.sum_univ_two]

theorem fineProduct_pos (i j : Fin 2) : 0 < fineProduct i j := by
  rw [← fineFactor_sq]
  exact positive_mul _ _ fineFactor_pos fineFactor_pos i j

noncomputable def fromLogOdds (t : ℝ) : PositiveRow (Fin 2) :=
  binaryRow (Real.exp t / (1 + Real.exp t))
    (div_pos (Real.exp_pos t) (by positivity))
    ((div_lt_one (by positivity)).mpr (by linarith))

theorem logOdds_fromLogOdds (t : ℝ) : logOdds (fromLogOdds t) = t := by
  have h : 0 < 1 + Real.exp t := by positivity
  change Real.log ((Real.exp t / (1 + Real.exp t)) / (1 - Real.exp t / (1 + Real.exp t))) = t
  have he : 1 - Real.exp t / (1 + Real.exp t) = (1 + Real.exp t)⁻¹ := by
    field_simp
    ring
  rw [he, div_inv_eq_mul, div_mul_cancel₀ _ h.ne', Real.log_exp]

noncomputable def fineNext (t : ℝ) : ℝ :=
  logOdds (normalizedRow (fromLogOdds t) fineProduct fineProduct_pos)

theorem fineNext_formula (t : ℝ) :
    fineNext t = Real.log ((11 * Real.exp t + 5) / (10 * Real.exp t + 6)) := by
  let x := fromLogOdds t
  have hm := (roundMass_pos x fineProduct fineProduct_pos).ne'
  unfold fineNext logOdds
  change Real.log (((x.val ᵥ* fineProduct) 0 / mass (x.val ᵥ* fineProduct)) /
    ((x.val ᵥ* fineProduct) 1 / mass (x.val ᵥ* fineProduct))) = _
  rw [div_div_div_cancel_right₀ hm]
  congr 1
  have hp : 0 < 1 + Real.exp t := by positivity
  have hq : 0 < 10 * Real.exp t + 6 := by positivity
  have hrow (j : Fin 2) :
      (x.val ᵥ* fineProduct) j =
      (Real.exp t * fineProduct 0 j + fineProduct 1 j) / (1 + Real.exp t) := by
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    change Real.exp t / (1 + Real.exp t) * _ +
      (1 - Real.exp t / (1 + Real.exp t)) * _ = _
    field_simp
    ring
  rw [hrow, hrow, div_div_div_cancel_right₀ hp.ne']
  norm_num [fineProduct, add_comm, mul_comm]

theorem fineNext_zero : fineNext 0 = 0 := by
  rw [fineNext_formula, Real.exp_zero]
  norm_num

theorem fineNext_sign (t : ℝ) :
    (t < 0 → t < fineNext t ∧ fineNext t < 0) ∧
    (0 < t → 0 < fineNext t ∧ fineNext t < t) := by
  rw [fineNext_formula]
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos t
  have hd : 0 < 10 * r + 6 := by positivity
  have hq : 0 < (11 * r + 5) / (10 * r + 6) := by positivity
  have hidentity : r * (10 * r + 6) - (11 * r + 5) = (r - 1) * (10 * r + 5) := by ring
  have ht : 0 < 10 * r + 5 := by positivity
  constructor
  · intro h
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr h
    refine ⟨?_, Real.log_neg hq ((div_lt_one hd).mpr (by linarith))⟩
    have htlt : r < (11 * r + 5) / (10 * r + 6) := (lt_div_iff₀ hd).mpr (by
      linarith [mul_neg_of_neg_of_pos (sub_neg.mpr hr1) ht])
    simpa only [r, Real.log_exp] using Real.log_lt_log hr htlt
  · intro h
    have hr1 : 1 < r := Real.one_lt_exp_iff.mpr h
    refine ⟨Real.log_pos ((one_lt_div hd).mpr (by linarith)), ?_⟩
    have htlt : (11 * r + 5) / (10 * r + 6) < r := (div_lt_iff₀ hd).mpr (by
      linarith [mul_pos (sub_pos.mpr hr1) ht])
    simpa only [r, Real.log_exp] using Real.log_lt_log hq htlt

noncomputable def fineReward (t : ℝ) : ℝ :=
  Real.log (mass ((fromLogOdds t).val ᵥ* (fineFactor * fineFactor)))

theorem fineReward_formula (t : ℝ) :
    fineReward t = Real.log (11 + 10 * (Real.exp t / (1 + Real.exp t))) := by
  unfold fineReward
  rw [fineFactor_sq]
  congr 1
  simp [mass, Matrix.vecMul, dotProduct, Fin.sum_univ_two, fineProduct, fromLogOdds, binaryRow]
  ring

theorem fineReward_strictMono : StrictMono fineReward := by
  intro t s hts
  rw [fineReward_formula, fineReward_formula]
  apply Real.log_lt_log (by positivity)
  have h : Real.exp t / (1 + Real.exp t) < Real.exp s / (1 + Real.exp s) :=
    (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by
      linarith [Real.exp_lt_exp.mpr hts])
  linarith

theorem separated_grid_nearest_left (d z : ℝ) (hd : 0 < d) (hz : -d < z) (hz0 : z < 0)
    (g : ℝ) (hg : g ≤ -d ∨ d ≤ g) (hne : g ≠ -d) : |z - -d| < |z - g| := by
  rcases hg with hg | hg
  · rw [abs_of_pos (sub_pos.mpr hz), abs_of_pos (sub_pos.mpr (hg.trans_lt hz))]
    linarith [lt_of_le_of_ne hg hne]
  · rw [abs_of_pos (sub_pos.mpr hz), abs_of_neg (sub_neg.mpr (hz0.trans (hd.trans_le hg)))]
    linarith

theorem separated_grid_nearest_right (d z : ℝ) (hd : 0 < d) (hz : z < d) (hz0 : 0 < z)
    (g : ℝ) (hg : g ≤ -d ∨ d ≤ g) (hne : g ≠ d) : |z - d| < |z - g| := by
  have h := separated_grid_nearest_left d (-z) hd (by linarith) (by linarith) (-g)
    (by rcases hg with hg | hg
        · right; linarith
        · left; linarith) (by intro he; apply hne; linarith)
  rw [show -z - -d = -(z - d) by ring, show -z - -g = -(z - g) by ring, abs_neg, abs_neg] at h
  exact h

/-- A nearest grid point in log-odds coordinates, with a fixed choice at ties. -/
noncomputable def realNearest (grid : Finset ℝ) (hg : grid.Nonempty) (z : ℝ) : grid :=
  let h := Finset.exists_min_image grid (fun g => |z - g|) hg
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩

theorem realNearest_min (grid : Finset ℝ) (hg : grid.Nonempty) (z : ℝ) (g : grid) :
    |z - (realNearest grid hg z).val| ≤ |z - g.val| :=
  (Classical.choose_spec (Finset.exists_min_image grid (fun a => |z - a|) hg)).2 g.val g.property

theorem fine_grid_fixed (grid : Finset ℝ) (hg : grid.Nonempty) (d : ℝ) (hd : 0 < d)
    (hsep : ∀ g ∈ grid, g ≤ -d ∨ d ≤ g) (hl : -d ∈ grid) (hr : d ∈ grid) :
    (realNearest grid hg (fineNext (-d))).val = -d ∧
    (realNearest grid hg (fineNext d)).val = d := by
  have hl' := (fineNext_sign (-d)).1 (neg_neg_of_pos hd)
  have hr' := (fineNext_sign d).2 hd
  constructor
  · by_contra! hne
    have hnear := realNearest_min grid hg (fineNext (-d)) ⟨-d, hl⟩
    have hstrict := separated_grid_nearest_left d (fineNext (-d)) hd hl'.1 hl'.2 _
      (hsep _ (realNearest grid hg (fineNext (-d))).property) hne
    exact (not_lt_of_ge hnear) hstrict
  · by_contra! hne
    have hnear := realNearest_min grid hg (fineNext d) ⟨d, hr⟩
    have hstrict := separated_grid_nearest_right d (fineNext d) hd hr'.2 hr'.1 _
      (hsep _ (realNearest grid hg (fineNext d)).property) hne
    exact (not_lt_of_ge hnear) hstrict

theorem fineNext_invariant {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    fineNext t ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases lt_trichotomy t 0 with h | h | h
  · exact ⟨ht.1.trans (fineNext_sign t |>.1 h).1.le,
      ((fineNext_sign t).1 h).2.le.trans zero_le_one⟩
  · subst t
    rw [fineNext_zero]
    norm_num
  · exact ⟨(neg_nonpos.mpr zero_le_one).trans (fineNext_sign t |>.2 h).1.le,
      ((fineNext_sign t).2 h).2.le.trans ht.2⟩

/-- Existence of arbitrarily fine grids leaving a symmetric gap at the true fixed point. -/
theorem fine_grid_exists (h : ℝ) (hh : 0 < h) :
    ∃ (d : ℝ) (grid : Finset ℝ), 0 < d ∧ d < h ∧ -d ∈ grid ∧ d ∈ grid ∧
      (∀ g ∈ grid, g ∈ Set.Icc (-1 : ℝ) 1 ∧ (g ≤ -d ∨ d ≤ g)) ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∃ g ∈ grid, |t - g| < h := by
  classical
  let d := min (h / 2) (1 / 2)
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have hdh : d < h := (min_le_left _ _).trans_lt (by linarith)
  have hd1 : d ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let region := Set.Icc (-1 : ℝ) (-d) ∪ Set.Icc d 1
  have hc : IsCompact region := isCompact_Icc.union isCompact_Icc
  obtain ⟨centers, hcenters, hf, hcover⟩ := hc.finite_cover_balls hh
  let grid := insert (-d) (insert d hf.toFinset)
  have hmem (g : ℝ) (hg : g ∈ grid) : g ∈ region := by
    simp only [grid, Finset.mem_insert, Set.Finite.mem_toFinset] at hg
    rcases hg with rfl | rfl | hg
    · exact Or.inl ⟨by linarith, le_rfl⟩
    · exact Or.inr ⟨le_rfl, hd1⟩
    · exact hcenters hg
  refine ⟨d, grid, hd, hdh, by simp [grid], by simp [grid], ?_, ?_⟩
  · intro g hg
    rcases hmem g hg with hg | hg
    · exact ⟨⟨hg.1, by linarith [hg.2]⟩, Or.inl hg.2⟩
    · exact ⟨⟨by linarith [hg.1], hg.2⟩, Or.inr hg.1⟩
  · intro t ht
    by_cases hm : t ∈ region
    · obtain ⟨g, hg, htball⟩ := Set.mem_iUnion₂.mp (hcover hm)
      exact ⟨g, by simp [grid, hg], by simpa only [Metric.mem_ball, Real.dist_eq] using htball⟩
    · have hleft : -d < t := by
        by_contra! hlt
        exact hm (Or.inl ⟨ht.1, hlt⟩)
      have hright : t < d := by
        by_contra! hgt
        exact hm (Or.inr ⟨hgt, ht.2⟩)
      by_cases hneg : t ≤ 0
      · exact ⟨-d, by simp [grid], by
          rw [abs_of_pos (sub_pos.mpr hleft)]
          linarith⟩
      · exact ⟨d, by simp [grid], by
          rw [abs_of_neg (sub_neg.mpr hright)]
          linarith⟩

noncomputable def fineGame (grid : Finset ℝ) (hg : grid.Nonempty) (w : grid → ℝ) (g : grid) : ℝ :=
  projected ({()} : Finset Unit) ({()} : Finset Unit)
    (Finset.singleton_nonempty ()) (Finset.singleton_nonempty ())
    (fun t _ _ => fineReward t) (fun t _ _ => fineNext t) Subtype.val (realNearest grid hg) w g

theorem fineGame_apply (grid : Finset ℝ) (hg : grid.Nonempty) (w : grid → ℝ) (g : grid) :
    fineGame grid hg w g = fineReward g.val + w (realNearest grid hg (fineNext g.val)) := by
  simp only [fineGame, projected, shapley, orderedValue, Finset.inf'_singleton,
    Finset.sup'_singleton]

theorem fineGame_no_scalar_eigenpair (grid : Finset ℝ) (hg : grid.Nonempty) (d : ℝ)
    (hd : 0 < d) (hsep : ∀ g ∈ grid, g ≤ -d ∨ d ≤ g) (hl : -d ∈ grid) (hr : d ∈ grid) :
    ¬ ∃ (rho : ℝ) (w : grid → ℝ), ∀ g, fineGame grid hg w g = w g + rho := by
  rintro ⟨rho, w, heig⟩
  obtain ⟨hleft, hright⟩ := fine_grid_fixed grid hg d hd hsep hl hr
  have h1 : realNearest grid hg (fineNext (-d)) = ⟨-d, hl⟩ := Subtype.ext hleft
  have h2 : realNearest grid hg (fineNext d) = ⟨d, hr⟩ := Subtype.ext hright
  have hL := heig ⟨-d, hl⟩
  have hR := heig ⟨d, hr⟩
  rw [fineGame_apply] at hL hR
  dsimp only at hL hR
  rw [h1] at hL
  rw [h2] at hR
  linarith [fineReward_strictMono (show -d < d by linarith)]

theorem fineGame_fixed_slope (grid : Finset ℝ) (hg : grid.Nonempty) (g : grid)
    (hfix : realNearest grid hg (fineNext g.val) = g) (n : ℕ) (hn : 0 < n) :
    ((fineGame grid hg)^[n]) 0 g / (n : ℝ) = fineReward g.val := by
  have h : ∀ k : ℕ, ((fineGame grid hg)^[k]) 0 g = (k : ℝ) * fineReward g.val := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', fineGame_apply, hfix, ih, Nat.cast_succ]
      ring
  rw [h]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  exact mul_div_cancel_left₀ _ hnR

theorem fineReward_zero : fineReward 0 = Real.log 16 := by
  rw [fineReward_formula, Real.exp_zero]
  norm_num

theorem fineReward_continuous : Continuous fineReward := by
  have h : Continuous (fun t : ℝ => 11 + 10 * (Real.exp t / (1 + Real.exp t))) :=
    continuous_const.add (continuous_const.mul
      (Real.continuous_exp.div (continuous_const.add Real.continuous_exp) fun _ => by positivity))
  have he : fineReward = fun t => Real.log (11 + 10 * (Real.exp t / (1 + Real.exp t))) :=
    funext fineReward_formula
  rw [he]
  exact h.log fun _ => by positivity

/-- Every positive mesh radius admits two distinct exact slopes for one fixed matrix. -/
theorem arbitrarily_fine_no_scalar_eigenpair (h : ℝ) (hh : 0 < h) :
    ∃ (grid : Finset ℝ) (hg : grid.Nonempty) (x y : grid),
      (∀ g ∈ grid, g ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, ∃ g ∈ grid, |t - g| < h) ∧
      (∀ n : ℕ, 0 < n →
        ((fineGame grid hg)^[n]) 0 x / (n : ℝ) <
          ((fineGame grid hg)^[n]) 0 y / (n : ℝ)) ∧
      ¬ ∃ (rho : ℝ) (w : grid → ℝ), ∀ g, fineGame grid hg w g = w g + rho := by
  obtain ⟨d, grid, hd, _, hl, hr, hsep, hcover⟩ := fine_grid_exists h hh
  let hg : grid.Nonempty := ⟨d, hr⟩
  have hsep' : ∀ g ∈ grid, g ≤ -d ∨ d ≤ g := fun g hmem => (hsep g hmem).2
  obtain ⟨hleft, hright⟩ := fine_grid_fixed grid hg d hd hsep' hl hr
  refine ⟨grid, hg, ⟨-d, hl⟩, ⟨d, hr⟩, fun g hmem => (hsep g hmem).1, hcover, ?_, ?_⟩
  · intro n hn
    rw [fineGame_fixed_slope grid hg ⟨-d, hl⟩ (Subtype.ext hleft) n hn,
      fineGame_fixed_slope grid hg ⟨d, hr⟩ (Subtype.ext hright) n hn]
    exact fineReward_strictMono (by linarith : -d < d)
  · exact fineGame_no_scalar_eigenpair grid hg d hd hsep' hl hr

end ProjectedShapley
