import OrderConvexMasses.Boundary
import OrderConvexMasses.Example
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Spectral characterization of the two-site trace-budget model -/

namespace OrderConvexMasses

open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

noncomputable def minEigenvalue {H : Matrix n n ℂ} (h : H.IsHermitian) : ℝ :=
  (Finset.univ.image h.eigenvalues).min' (Finset.univ_nonempty.image _)

noncomputable def maxEigenvalue {H : Matrix n n ℂ} (h : H.IsHermitian) : ℝ :=
  (Finset.univ.image h.eigenvalues).max' (Finset.univ_nonempty.image _)

private theorem exists_eigen_min {H : Matrix n n ℂ} (h : H.IsHermitian) :
    ∃ i, h.eigenvalues i = minEigenvalue h :=
  Finset.mem_image.mp (Finset.min'_mem _ _) |>.imp fun _ hi => hi.2

private theorem exists_eigen_max {H : Matrix n n ℂ} (h : H.IsHermitian) :
    ∃ i, h.eigenvalues i = maxEigenvalue h :=
  Finset.mem_image.mp (Finset.max'_mem _ _) |>.imp fun _ hi => hi.2

private theorem min_le_eigen {H : Matrix n n ℂ} (h : H.IsHermitian) (i : n) :
    minEigenvalue h ≤ h.eigenvalues i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private theorem eigen_le_max {H : Matrix n n ℂ} (h : H.IsHermitian) (i : n) :
    h.eigenvalues i ≤ maxEigenvalue h :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem eigenvalue_pair_bounds {H A : Matrix n n ℂ} (h : H.IsHermitian) (hA : 0 ≤ A) :
    minEigenvalue h * budget A ≤ pair H A ∧ pair H A ≤ maxEigenvalue h * budget A := by
  have hmin : minEigenvalue h • (1 : Matrix n n ℂ) ≤ H := by
    rw [← Algebra.algebraMap_eq_smul_one, algebraMap_le_iff_le_spectrum h.isSelfAdjoint,
      h.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i,rfl⟩
    exact min_le_eigen h i
  have hmax : H ≤ maxEigenvalue h • (1 : Matrix n n ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one, le_algebraMap_iff_spectrum_le h.isSelfAdjoint,
      h.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i,rfl⟩
    exact eigen_le_max h i
  have hcomm (B C : Matrix n n ℂ) : pair B C = pair C B := by unfold pair; rw [trace_mul_comm]
  constructor
  · have hPair := pair_mono hA.posSemidef hmin
    rw [hcomm A H, pair_smul] at hPair
    simpa [pair, budget] using hPair
  · have hPair := pair_mono hA.posSemidef hmax
    rw [hcomm A H, pair_smul] at hPair
    simpa [pair, budget] using hPair

theorem indefinite_eigenvalue_signs {H : Matrix n n ℂ} (h : H.IsHermitian)
    (hp : ¬ H.PosSemidef) (hn : ¬ (-H).PosSemidef) :
    minEigenvalue h < 0 ∧ 0 < maxEigenvalue h := by
  constructor
  · by_contra! hmin
    exact hp (h.posSemidef_iff_eigenvalues_nonneg.mpr fun i => hmin.trans (min_le_eigen h i))
  · by_contra! hmax
    apply hn
    have hH0 : H ≤ 0 := by
      rw [← map_zero (algebraMap ℝ (Matrix n n ℂ)), le_algebraMap_iff_spectrum_le h.isSelfAdjoint,
        h.spectrum_real_eq_range_eigenvalues]
      rintro _ ⟨i,rfl⟩
      exact (eigen_le_max h i).trans hmax
    simpa only [zero_sub] using Matrix.le_iff.mp hH0

omit [Nonempty n] in
private theorem eigenatom_pair {H : Matrix n n ℂ} (h : H.IsHermitian) (i : n) :
    pair H (outer ⇑(h.eigenvectorBasis i)) = h.eigenvalues i := by
  rw [pair_outer]
  exact (h.eigenvalues_eq i).symm

omit [Nonempty n] in
private theorem eigenatom_budget {H : Matrix n n ℂ} (h : H.IsHermitian) (i : n) :
    budget (outer ⇑(h.eigenvectorBasis i)) = 1 := by
  rw [budget, outer, Matrix.trace_vecMulVec,
    ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
  simp [h.eigenvectorBasis.orthonormal.1 i]

omit [Nonempty n] in
private theorem identity_budget : budget (1 : Matrix n n ℂ) = (Fintype.card n : ℝ) := by
  simp [budget, Matrix.trace_one]

private theorem positive_iff_interval {H : Matrix n n ℂ} (h : H.IsHermitian)
    (hp : ¬ H.PosSemidef) (hn : ¬ (-H).PosSemidef) {T c : ℝ} (_hT : 0 < T) :
    (∃ A ∈ TwoSite H T c, budget A < T) ↔
      T * minEigenvalue h < c ∧ c < T * maxEigenvalue h := by
  classical
  have hs := indefinite_eigenvalue_signs h hp hn
  constructor
  · rintro ⟨A,hA,hslack⟩
    obtain ⟨hpos,_,hc⟩ := (twoSite_iff (Classical.arbitrary n) T c).mp hA
    have hb := eigenvalue_pair_bounds h hpos
    exact ⟨by nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hslack) hs.1],
      by nlinarith [mul_pos (sub_pos.mpr hslack) hs.2]⟩
  · intro hc
    obtain ⟨iMin,hiMin⟩ := exists_eigen_min h
    obtain ⟨iMax,hiMax⟩ := exists_eigen_max h
    let i := if 0 ≤ c then iMax else iMin
    let a := c / h.eigenvalues i
    have ha : 0 ≤ a ∧ a < T := by
      by_cases hc0 : 0 ≤ c
      · have hden : 0 < h.eigenvalues i := by simpa [i,hc0,hiMax] using hs.2
        exact ⟨div_nonneg hc0 hden.le, (div_lt_iff₀ hden).mpr
          (by simpa [i,hc0,hiMax] using hc.2)⟩
      · have hden : h.eigenvalues i < 0 := by simpa [i,hc0,hiMin] using hs.1
        exact ⟨div_nonneg_of_nonpos (le_of_not_ge hc0) hden.le,
          (div_lt_iff_of_neg hden).mpr (by simpa [i,hc0,hiMin] using hc.1)⟩
    have hne : h.eigenvalues i ≠ 0 := by
      by_cases hc0 : 0 ≤ c
      · simpa [i,hc0,hiMax] using hs.2.ne'
      · simpa [i,hc0,hiMin] using hs.1.ne
    let A := a • outer ⇑(h.eigenvectorBasis i)
    have hb : budget A = a := by rw [show A = _ from rfl, budget_smul, eigenatom_budget, mul_one]
    refine ⟨A, (twoSite_iff i T c).mpr ⟨?_, hb ▸ ha.2.le, ?_⟩, hb ▸ ha.2⟩
    · exact smul_nonneg ha.1 (outer_nonneg _)
    · rw [show A = _ from rfl, pair_smul, eigenatom_pair]
      exact div_mul_cancel₀ c hne

theorem twoSite_spectral_orderConvex_iff {H : Matrix n n ℂ} (h : H.IsHermitian)
    (hp : ¬ H.PosSemidef) (hn : ¬ (-H).PosSemidef) {T c : ℝ} (hT : 0 < T) :
    OrderConvex (TwoSite H T c) ↔
      c ∉ Set.Ioo (T * minEigenvalue h) (T * maxEigenvalue h) := by
  classical
  let i := Classical.arbitrary n
  change OrderConvex (TwoSite H T c) ↔ ¬ (T * minEigenvalue h < c ∧ c < T * maxEigenvalue h)
  rw [twoSite_orderConvex_iff_no_slack i h hp hn, ← positive_iff_interval h hp hn hT]
  constructor
  · rintro hs ⟨A,hA,hlt⟩
    exact hlt.ne (hs A hA)
  · intro hs A hA
    exact le_antisymm ((twoSite_iff i T c).mp hA).2.1 (le_of_not_gt fun hh => hs ⟨A,hA,hh⟩)


omit [Nonempty n] in
private theorem identity_pair {H : Matrix n n ℂ} : pair H 1 = budget H := by simp [pair, budget]

theorem interval_has_posDef_slack {H : Matrix n n ℂ} (h : H.IsHermitian)
    (hp : ¬ H.PosSemidef) (hn : ¬ (-H).PosSemidef) {T c : ℝ} (hT : 0 < T)
    (hc : c ∈ Set.Ioo (T * minEigenvalue h) (T * maxEigenvalue h)) :
    ∃ A ∈ TwoSite H T c, A.PosDef ∧ budget A < T := by
  classical
  let t' (e : ℝ) := T - e * Fintype.card n
  let c' (e : ℝ) := c - e * budget H
  have ht0 : Continuous t' := by unfold t'; fun_prop
  have hc0 : Continuous c' := by unfold c'; fun_prop
  have ht : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < t' e :=
    continuousAt_const.eventually_lt ht0.continuousAt (by simpa [t'] using hT)
  have hl : ∀ᶠ e in 𝓝 (0 : ℝ), t' e * minEigenvalue h < c' e :=
    (ht0.mul continuous_const).continuousAt.eventually_lt hc0.continuousAt
      (by simpa [t',c'] using hc.1)
  have hu : ∀ᶠ e in 𝓝 (0 : ℝ), c' e < t' e * maxEigenvalue h :=
    hc0.continuousAt.eventually_lt (ht0.mul continuous_const).continuousAt
      (by simpa [t',c'] using hc.2)
  have hneigh := (ht.and (hl.and hu))
  change {e : ℝ | 0 < t' e ∧ t' e * minEigenvalue h < c' e ∧
    c' e < t' e * maxEigenvalue h} ∈ 𝓝 0 at hneigh
  obtain ⟨r, hr, hExt⟩ := Metric.mem_nhds_iff.mp hneigh
  let e := r / 2
  have he : 0 < e := half_pos hr
  have hBall : e ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos he]
    exact half_lt_self hr
  obtain ⟨ht',hl',hu'⟩ := hExt hBall
  obtain ⟨A,hA,hSlack⟩ := (positive_iff_interval h hp hn ht').mpr ⟨hl',hu'⟩
  let i := Classical.arbitrary n
  obtain ⟨hAz,_,hAc⟩ := (twoSite_iff i (t' e) (c' e)).mp hA
  let V : Matrix n n ℂ := e • 1 + A
  have hv : V.PosDef := (Matrix.PosDef.one.smul he).add_posSemidef hAz.posSemidef
  have hV : budget V < T := by
    change budget (e • 1 + A) < T
    rw [budget_add, budget_smul, identity_budget]
    dsimp [t'] at hSlack
    linarith
  refine ⟨V,(twoSite_iff i T c).mpr ⟨hv.posSemidef.nonneg,hV.le,?_⟩,hv,hV⟩
  change pair H (e • 1 + A) = c
  rw [pair_add, pair_smul, identity_pair, hAc]
  simp [c']

/-- Every spectral interior datum has two positive definite endpoints with a forbidden
nonzero rank-one increment in their order interval. -/
theorem twoSite_spectral_positive_rank_one {H : Matrix n n ℂ} (h : H.IsHermitian)
    (hp : ¬ H.PosSemidef) (hn : ¬ (-H).PosSemidef) {T c : ℝ} (hT : 0 < T)
    (hc : c ∈ Set.Ioo (T * minEigenvalue h) (T * maxEigenvalue h)) :
    ∃ A B : Matrix n n ℂ, ∃ u : n → ℂ,
      A ∈ TwoSite H T c ∧ B ∈ TwoSite H T c ∧ A.PosDef ∧ B.PosDef ∧ u ≠ 0 ∧
        A + outer u ≤ B ∧ A + outer u ∉ TwoSite H T c := by
  obtain ⟨A,hA,hAd,hSlack⟩ := interval_has_posDef_slack h hp hn hT hc
  obtain ⟨im,him⟩ := exists_eigen_min h
  obtain ⟨ip,hip⟩ := exists_eigen_max h
  obtain ⟨hm,hp'⟩ := indefinite_eigenvalue_signs h hp hn
  let m := minEigenvalue h
  let p := maxEigenvalue h
  let r := (T - budget A) / (2 * (p-m))
  have hr : 0 < r := div_pos (sub_pos.mpr hSlack) (by change 0 < 2 * (p-m); linarith)
  let D : Matrix n n ℂ := (r * (-m)) • outer ⇑(h.eigenvectorBasis ip)
  let E : Matrix n n ℂ := (r * p) • outer ⇑(h.eigenvectorBasis im)
  have hD : 0 ≤ D := smul_nonneg (mul_nonneg hr.le (neg_nonneg.mpr hm.le)) (outer_nonneg _)
  have hE : 0 ≤ E := smul_nonneg (mul_nonneg hr.le hp'.le) (outer_nonneg _)
  let B := (A + D) + E
  have hB : B.PosDef := (hAd.add_posSemidef hD.posSemidef).add_posSemidef hE.posSemidef
  let u : n → ℂ := Real.sqrt (r * (-m)) • ⇑(h.eigenvectorBasis ip)
  have hUD : outer u = D := outer_scale _ _ (mul_nonneg hr.le (neg_nonneg.mpr hm.le))
  have hDpair : pair H D = (r * (-m))*p := by
    change pair H ((r * (-m)) • outer ⇑(h.eigenvectorBasis ip)) = _
    rw [pair_smul, eigenatom_pair, hip]
  have hEpair : pair H E = (r*p)*m := by
    change pair H ((r * p) • outer ⇑(h.eigenvectorBasis im)) = _
    rw [pair_smul, eigenatom_pair, him]
  have hDpos : 0 < pair H D := by
    rw [hDpair]
    exact mul_pos (mul_pos hr (neg_pos.mpr hm)) hp'
  have huv : u ≠ 0 := by
    intro h0
    have hz : outer u = 0 := by simp [h0, outer]
    rw [← hUD,hz,pair_zero] at hDpos
    exact (lt_irrefl _ hDpos)
  have hBbud : budget B ≤ T := by
    change budget (A + D + E) ≤ T
    rw [budget_add, budget_add]
    have hd : budget D = r * (-m) := by
      change budget ((r * (-m)) • outer ⇑(h.eigenvectorBasis ip)) = _
      rw [budget_smul, eigenatom_budget, mul_one]
    have he : budget E = r * p := by
      change budget ((r * p) • outer ⇑(h.eigenvectorBasis im)) = _
      rw [budget_smul, eigenatom_budget, mul_one]
    rw [hd,he]
    have hden : (2 * (p-m)) ≠ 0 := by
      change 2 * (maxEigenvalue h - minEigenvalue h) ≠ 0
      linarith
    have heq : r * (2 * (p-m)) = T - budget A := div_mul_cancel₀ _ hden
    nlinarith
  have hAc := ((twoSite_iff im T c).mp hA).2.2
  have hBc : pair H B = c := by
    change pair H (A + D + E) = c
    rw [pair_add, pair_add, hAc, hDpair, hEpair]
    ring
  refine ⟨A,B,u,hA,(twoSite_iff im T c).mpr ⟨hB.posSemidef.nonneg,hBbud,hBc⟩,
    hAd,hB,huv,?_,?_⟩
  · rw [hUD]
    exact le_add_of_nonneg_right hE
  · intro hMid
    have heq := ((twoSite_iff im T c).mp hMid).2.2
    rw [hUD,pair_add,hAc] at heq
    linarith


/-- For a positive trace budget the extreme data are both physically attained at full trace. -/
theorem twoSite_spectral_endpoints {H : Matrix n n ℂ} (h : H.IsHermitian)
    {T : ℝ} (hT : 0 ≤ T) :
    (∃ A ∈ TwoSite H T (T * minEigenvalue h), budget A = T) ∧
      ∃ B ∈ TwoSite H T (T * maxEigenvalue h), budget B = T := by
  obtain ⟨i,hi⟩ := exists_eigen_min h
  obtain ⟨j,hj⟩ := exists_eigen_max h
  have hBuild (k : n) :
      ∃ A ∈ TwoSite H T (T * h.eigenvalues k), budget A = T := by
    let A := T • outer ⇑(h.eigenvectorBasis k)
    have ht : budget A = T := by
      change budget (T • outer ⇑(h.eigenvectorBasis k)) = T
      rw [budget_smul,eigenatom_budget,mul_one]
    refine ⟨A,(twoSite_iff k T _).mpr ⟨smul_nonneg hT (outer_nonneg _), ht.le,?_⟩,ht⟩
    change pair H (T • outer ⇑(h.eigenvectorBasis k)) = _
    rw [pair_smul,eigenatom_pair]
  exact ⟨hi ▸ hBuild i, hj ▸ hBuild j⟩

end OrderConvexMasses
