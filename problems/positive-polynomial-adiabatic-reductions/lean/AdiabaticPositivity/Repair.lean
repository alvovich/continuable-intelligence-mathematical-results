import AdiabaticPositivity.Coefficients
import Mathlib.Analysis.Analytic.CPolynomialDef
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Module

namespace AdiabaticPositivity

open scoped MatrixOrder Matrix.Norms.L2Operator Topology ComplexOrder ENNReal
open Filter Asymptotics
open Matrix

variable {ι : Type*}

/-- Univariate Taylor coefficients, evaluated through the chosen degree. -/
noncomputable def jet {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (c : ℕ → E) (p : ℕ) (t : ℝ) : E :=
  ∑ j ∈ Finset.range (p + 1), t ^ j • c j

theorem jet_eq_partialSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : FormalMultilinearSeries ℝ ℝ E) (p : ℕ) (t : ℝ) :
    jet P.coeff p t = P.partialSum (p + 1) t := by
  simp [jet, FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.apply_eq_prod_smul_coeff]

theorem jet_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (c : ℕ → E) (p : ℕ) : jet c p 0 = c 0 := by
  rw [jet, Finset.sum_range_succ']
  simp

theorem jet_continuous (c : ℕ → Matrix ι ι ℂ) (p : ℕ) : Continuous (jet c p) := by
  unfold jet
  exact continuous_finsetSum _ fun j _ => (continuous_id.pow j).smul continuous_const

theorem jet_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℕ → E) (p : ℕ) (x : ℝ) : AnalyticAt ℝ (jet c p) x := by
  unfold jet
  exact Finset.analyticAt_fun_sum _ fun j _ => (analyticAt_id.pow j).smul analyticAt_const

theorem jet_hermitian (c : ℕ → Matrix ι ι ℂ) (hc : ∀ j, IsSelfAdjoint (c j))
    (p : ℕ) (t : ℝ) : IsSelfAdjoint (jet c p t) := by
  change star (jet c p t) = jet c p t
  rw [jet, star_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [star_smul, star_trivial, hc j]

/-- The channel repair is degree at most p+1 and agrees with the given jet through p. -/
noncomputable def repaired {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℕ → E) (p : ℕ) (D : E) (a t : ℝ) : E :=
  jet c p t + (a * t ^ (p + 1)) • (D - c 0)

theorem repair_eq_jet {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℕ → E) (p : ℕ) (D : E) (a t : ℝ) :
    repaired c p D a t =
      jet (fun j => if j = p + 1 then a • (D - c 0) else c j) (p + 1) t := by
  unfold repaired jet
  rw [Finset.sum_range_succ (f := fun j => t ^ j • if j = p + 1 then a • (D - c 0) else c j)]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [if_neg (ne_of_lt (Finset.mem_range.mp hj))]
  · rw [if_pos rfl, smul_smul, mul_comm]

theorem repair_eq_complete_jet {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℕ → E) (p : ℕ) (D : E) (a t : ℝ) :
    repaired c p D a t = jet (complete p c (a • (D - c 0))) (p + 1) t := by
  rw [repair_eq_jet]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j ≤ p + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hjp : j = p + 1
  · subst j
    simp [complete]
  · simp [complete, hjp, show j ≤ p by omega]

theorem repaired_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℕ → E) (p : ℕ) (D : E) (a x : ℝ) : AnalyticAt ℝ (repaired c p D a) x := by
  exact (jet_analyticAt _ _ x).congr (.of_forall fun t => (repair_eq_complete_jet c p D a t).symm)

theorem eq_on_nhds_of_eq_from_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (heq : ∀ᶠ t in 𝓝[Set.Ici 0] 0, f t = g t) : ∀ᶠ t in 𝓝 0, f t = g t := by
  apply (hf.frequently_eq_iff_eventually_eq hg).mp
  have h := (heq.filter_mono (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)).frequently
  exact h.filter_mono (nhdsWithin_mono 0 fun _ ht => ne_of_gt ht)

theorem analytic_affine_coeff {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℝ → E} {P : FormalMultilinearSeries ℝ ℝ E} (hF : HasFPowerSeriesAt F P 0)
    (L : E →L[ℝ] V) (w : V) (h : ∀ᶠ t in 𝓝[Set.Ici 0] 0, L (F t) = w) :
    L (P.coeff 0) = w ∧ ∀ j, 0 < j → L (P.coeff j) = 0 := by
  have hLF := hF.elim fun r hr => (L.comp_hasFPowerSeriesOnBall hr).hasFPowerSeriesAt
  have hw : HasFPowerSeriesAt (fun _ : ℝ => w)
      (constFormalMultilinearSeries ℝ ℝ w) 0 := hasFPowerSeriesAt_const
  have heq := hLF.eq_formalMultilinearSeries_of_eventually hw
    (eq_on_nhds_of_eq_from_right hLF.analyticAt hw.analyticAt h)
  have hj (j : ℕ) := congrArg (fun q : FormalMultilinearSeries ℝ ℝ V => q.coeff j) heq
  refine ⟨?_, fun j hjp => ?_⟩
  · exact hj 0
  · have hj' := hj j
    change L (P.coeff j) = constFormalMultilinearSeries ℝ ℝ w j (fun _ => 1) at hj'
    rw [constFormalMultilinearSeries_apply_of_nonzero (Nat.ne_of_gt hjp),
      _root_.zero_apply] at hj'
    exact hj'

section Maps

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]

theorem map_jet (L : E →ₗ[ℝ] V) (c : ℕ → E) (p : ℕ) (t : ℝ) :
    L (jet c p t) = jet (L ∘ c) p t := by
  simp [jet, map_sum]

theorem map_repaired (L : E →ₗ[ℝ] V) (c : ℕ → E) (p : ℕ) (D : E) (a t : ℝ) :
    L (repaired c p D a t) = repaired (L ∘ c) p (L D) a t := by
  simp [repaired, map_jet]

theorem jet_constant_image (c : ℕ → E) (L : E →ₗ[ℝ] V) (w : V)
    (hzero : L (c 0) = w) (hpos : ∀ j, 0 < j → L (c j) = 0) (p : ℕ) (t : ℝ) :
    L (jet c p t) = w := by
  rw [map_jet, jet, Finset.sum_range_succ']
  simp [hzero, hpos]

/-- A shared affine constraint such as trace normalization is preserved exactly. -/
theorem repaired_affine (c : ℕ → E) (L : E →ₗ[ℝ] V) (w : V) (D : E) (a t : ℝ)
    (hzero : L (c 0) = w) (hpos : ∀ j, 0 < j → L (c j) = 0) (hD : L D = w) (p : ℕ) :
    L (repaired c p D a t) = w := by
  simp [repaired, jet_constant_image c L w hzero hpos, hD, hzero]

end Maps

variable [Fintype ι] [DecidableEq ι]

/-- An operator-norm remainder controls the error in the positive-semidefinite order. -/
theorem lower_of_approximation {F P : Matrix ι ι ℂ} {b : ℝ} (hF : 0 ≤ F)
    (hP : IsSelfAdjoint P) (h : ‖F - P‖ ≤ b) : -(b • (1 : Matrix ι ι ℂ)) ≤ P := by
  have hFP : IsSelfAdjoint (F - P) := (IsSelfAdjoint.of_nonneg hF).sub hP
  have hle := hFP.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at hle
  have hb : ‖F - P‖ • (1 : Matrix ι ι ℂ) ≤ b • 1 :=
    smul_le_smul_of_nonneg_right h zero_le_one
  have hf := (add_le_add_iff_right P).2 (hle.trans hb)
  rw [sub_add_cancel] at hf
  have hn : (0 : Matrix ι ι ℂ) ≤ b • 1 + P := hF.trans hf
  exact (neg_le_iff_add_nonneg').2 hn

/-- A strictly feasible direction repairs an order-p analytic channel jet. -/
theorem repaired_nonneg {c : ℕ → Matrix ι ι ℂ} {F D : Matrix ι ι ℂ}
    {p : ℕ} {a t d M : ℝ} (hc : ∀ j, IsSelfAdjoint (c j))
    (hF : 0 ≤ F) (hd : d • 1 ≤ D)
    (hsmall : ‖jet c p t - c 0‖ ≤ d / 2)
    (happrox : ‖F - jet c p t‖ ≤ M * t ^ (p + 1))
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hM : 0 ≤ M) (hle : M ≤ a * (d / 2))
    (hscale : a * t ^ (p + 1) ≤ 1) : 0 ≤ repaired c p D a t := by
  let P := jet c p t
  let u := a * t ^ (p + 1)
  have hu : 0 ≤ u := mul_nonneg ha (pow_nonneg ht _)
  have hP := lower_of_approximation hF (jet_hermitian c hc p t) happrox
  have hδ : -((d / 2) • (1 : Matrix ι ι ℂ)) ≤ P - c 0 := by
    apply lower_of_approximation (F := 0) le_rfl ((jet_hermitian c hc p t).sub (hc 0))
    simpa only [zero_sub, norm_neg] using hsmall
  have hD : (d / 2) • (1 : Matrix ι ι ℂ) ≤ D + (P - c 0) := by
    have h := add_le_add hd hδ
    have he : d • (1 : Matrix ι ι ℂ) + -((d / 2) • 1) = (d / 2) • 1 := by module
    rwa [he] at h
  have hmix := add_le_add
    (smul_le_smul_of_nonneg_left hP (sub_nonneg.mpr hscale))
    (smul_le_smul_of_nonneg_left hD hu)
  have hnonneg : 0 ≤ (1 - u) * -(M * t ^ (p + 1)) + u * (d / 2) := by
    have hm := mul_le_mul_of_nonneg_right hle (pow_nonneg ht (p + 1))
    have hz := mul_nonneg hu (mul_nonneg hM (pow_nonneg ht (p + 1)))
    dsimp [u] at hz ⊢
    nlinarith only [hm, hz]
  have hl : 0 ≤ (1 - u) • -((M * t ^ (p + 1)) • (1 : Matrix ι ι ℂ)) +
      u • ((d / 2) • 1) := by
    rw [← neg_smul, smul_smul, smul_smul, ← add_smul]
    exact smul_nonneg hnonneg zero_le_one
  have hr : (1 - u) • P + u • (D + (P - c 0)) = repaired c p D a t := by
    unfold repaired
    change (1 - u) • P + u • (D + (P - c 0)) = P + u • (D - c 0)
    module
  rw [← hr]
  exact hl.trans hmix


theorem analytic_psd_coeff_hermitian {F : ℝ → Matrix ι ι ℂ}
    {P : FormalMultilinearSeries ℝ ℝ (Matrix ι ι ℂ)} (hF : HasFPowerSeriesAt F P 0)
    (hFpos : ∀ᶠ t in 𝓝[Set.Ici 0] 0, 0 ≤ F t) (j : ℕ) :
    IsSelfAdjoint (P.coeff j) := by
  let L : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ := (starL' ℝ).toContinuousLinearMap
  have hs := hF.elim fun r hr => (L.comp_hasFPowerSeriesOnBall hr).hasFPowerSeriesAt
  have heq : ∀ᶠ t in 𝓝[Set.Ici 0] (0 : ℝ), (L ∘ F) t = F t :=
    hFpos.mono fun _ ht => IsSelfAdjoint.of_nonneg ht
  have hp := hs.eq_formalMultilinearSeries_of_eventually hF
    (eq_on_nhds_of_eq_from_right hs.analyticAt hF.analyticAt heq)
  exact congrArg (fun q : FormalMultilinearSeries ℝ ℝ (Matrix ι ι ℂ) => q.coeff j) hp

/-- Every sufficiently large repair coefficient works on a right neighborhood of zero. -/
theorem eventually_repaired (F : ℝ → Matrix ι ι ℂ)
    (P : FormalMultilinearSeries ℝ ℝ (Matrix ι ι ℂ)) (p : ℕ) (D : Matrix ι ι ℂ)
    (hF : HasFPowerSeriesAt F P 0)
    (hFpos : ∀ᶠ t in 𝓝[Set.Ici 0] 0, 0 ≤ F t)
    {d : ℝ} (hd : 0 < d) (hD : d • 1 ≤ D) :
    ∃ a₀ : ℝ, 0 ≤ a₀ ∧ ∀ a, a₀ ≤ a →
      ∀ᶠ t in 𝓝[Set.Ici 0] 0, (repaired P.coeff p D a t).PosSemidef := by
  obtain ⟨M, hM⟩ := isBigO_iff.mp (hF.isBigO_sub_partialSum_pow (p + 1))
  let B := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨B / (d / 2), div_nonneg hB (by positivity), ?_⟩
  intro a ha
  have ha₀ : 0 ≤ a := (div_nonneg hB (by positivity)).trans ha
  have hBa : B ≤ a * (d / 2) := (div_le_iff₀ (by positivity)).mp ha
  have hsmall : ∀ᶠ t in 𝓝[Set.Ici 0] (0 : ℝ), ‖jet P.coeff p t - P.coeff 0‖ < d / 2 := by
    have hcont : Continuous (fun t => ‖jet P.coeff p t - P.coeff 0‖) :=
      ((jet_continuous P.coeff p).sub continuous_const).norm
    apply ((hcont.continuousAt.eventually_lt continuousAt_const) ?_).filter_mono nhdsWithin_le_nhds
    simp [jet_zero, hd]
  have hscale : ∀ᶠ t in 𝓝[Set.Ici 0] (0 : ℝ), a * t ^ (p + 1) < 1 := by
    have hcont : Continuous (fun t : ℝ => a * t ^ (p + 1)) :=
      continuous_const.mul (continuous_id.pow _)
    apply ((hcont.continuousAt.eventually_lt continuousAt_const) ?_).filter_mono nhdsWithin_le_nhds
    simp
  filter_upwards [hFpos, hM.filter_mono nhdsWithin_le_nhds, hsmall, hscale,
    self_mem_nhdsWithin] with t hFt hMt hst hsc ht
  have ht₀ : 0 ≤ t := ht
  have happ : ‖F t - jet P.coeff p t‖ ≤ B * t ^ (p + 1) := by
    rw [jet_eq_partialSum]
    simp only [zero_add, Real.norm_eq_abs, abs_of_nonneg ht₀, norm_pow] at hMt
    exact hMt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht₀ _))
  rw [← Matrix.nonneg_iff_posSemidef]
  exact repaired_nonneg (analytic_psd_coeff_hermitian hF hFpos) hFt hD hst.le
    happ ht₀ ha₀ hB hBa hsc.le


omit [Fintype ι] [DecidableEq ι] in
/-- One correction coefficient works for a finite family of linear matrix positivity tests. -/
theorem eventually_repaired_all {I E : Type*} [Finite I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : I → Type*} [∀ i, Finite (n i)] [∀ i, DecidableEq (n i)]
    {F : ℝ → E} {P : FormalMultilinearSeries ℝ ℝ E} (hF : HasFPowerSeriesAt F P 0)
    (p : ℕ) (D : E) (test : ∀ i, E →L[ℝ] Matrix (n i) (n i) ℂ)
    (hpos : ∀ i, ∀ᶠ t in 𝓝[Set.Ici 0] 0, 0 ≤ test i (F t))
    (hD : ∀ i, ∃ d : ℝ, 0 < d ∧ d • 1 ≤ test i D) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ t in 𝓝[Set.Ici 0] 0, ∀ i,
      (test i (repaired P.coeff p D a t)).PosSemidef := by
  let (i : I) : Fintype (n i) := Fintype.ofFinite _
  have h i := hF.elim fun r hr => ((test i).comp_hasFPowerSeriesOnBall hr).hasFPowerSeriesAt
  have hbound i : ∃ b : ℝ, 0 ≤ b ∧ ∀ a, b ≤ a →
      ∀ᶠ t in 𝓝[Set.Ici 0] 0, (test i (repaired P.coeff p D a t)).PosSemidef := by
    obtain ⟨d, hd, hi⟩ := hD i
    obtain ⟨b, hb, hbi⟩ := eventually_repaired _ _ p _ (h i) (hpos i) hd hi
    refine ⟨b, hb, fun a ha => (hbi a ha).mono fun t ht => ?_⟩
    change ((test i).toLinearMap (repaired P.coeff p D a t)).PosSemidef
    rw [map_repaired (test i).toLinearMap]
    exact ht
  choose b _ hb using hbound
  obtain ⟨B, hB⟩ := (Set.finite_range b).bddAbove
  refine ⟨max 0 B, le_max_left _ _, Filter.eventually_all.mpr fun i => ?_⟩
  exact hb i _ ((hB (Set.mem_range_self i)).trans (le_max_right _ _))


omit [Fintype ι] [DecidableEq ι] in
theorem jet_hasFiniteSeries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℕ → E) (p : ℕ) (h : ∀ k, p < k → c k = 0) :
    HasFiniteFPowerSeriesAt (jet c p) (fun k => ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (c k))
      0 (p + 1) := by
  refine ⟨∞, HasFiniteFPowerSeriesOnBall.mk' ?_ (by simp) ?_⟩
  · intro k hk
    rw [h k (by omega)]
    ext
    simp
  · intro t _
    simp [jet, ContinuousMultilinearMap.mkPiRing_apply]

omit [Fintype ι] [DecidableEq ι] in
/-- Analytic and degree-(p+1) polynomial feasibility coincide for a fixed finite jet. -/
theorem analytic_iff_polynomial {I E : Type*} [Finite I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : I → Type*}
    [∀ i, Finite (n i)] [∀ i, DecidableEq (n i)]
    (p : ℕ) (c : ℕ → E) (test : ∀ i, E →L[ℝ] Matrix (n i) (n i) ℂ) (D : E)
    (hD : ∀ i, ∃ d : ℝ, 0 < d ∧ d • 1 ≤ test i D) :
    (∃ F : ℝ → E, ∃ P : FormalMultilinearSeries ℝ ℝ E,
      HasFPowerSeriesAt F P 0 ∧ SameJet p P.coeff c ∧
        ∀ᶠ t in 𝓝[Set.Ici 0] 0, ∀ i, 0 ≤ test i (F t)) ↔
    (∃ x : ℕ → E, SameJet p x c ∧ (∀ k, p + 1 < k → x k = 0) ∧
        ∀ᶠ t in 𝓝[Set.Ici 0] 0, ∀ i, 0 ≤ test i (jet x (p + 1) t)) := by
  constructor
  · rintro ⟨F, P, hF, hc, hpos⟩
    obtain ⟨a, _, ha⟩ := eventually_repaired_all hF p D test
      (fun i => hpos.mono fun _ ht => ht i) hD
    let x := a • (D - P.coeff 0)
    refine ⟨complete p P.coeff x, fun k hk => ?_, fun k hk => complete_zero p _ _ hk, ?_⟩
    · exact (complete_sameJet p P.coeff x k hk).trans (hc k hk)
    · filter_upwards [ha] with t ht i
      rw [← repair_eq_complete_jet P.coeff p D a t]
      exact (ht i).nonneg
  · rintro ⟨x, hx, hz, hpos⟩
    refine ⟨_, _, (jet_hasFiniteSeries x (p + 1) hz).hasFPowerSeriesAt, ?_, hpos⟩
    intro k hk
    simpa [FormalMultilinearSeries.coeff] using hx k hk

end AdiabaticPositivity
