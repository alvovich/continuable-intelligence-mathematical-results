import FrozenSemigroupProducts.Spikes
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace FrozenSemigroupProducts

noncomputable abbrev Hilbert := Lp ℝ 2 (volume : Measure Circle)

noncomputable def multiplierAction (g : Circle → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) (f : Hilbert) : Hilbert :=
  ((Lp.memLp f).of_le_mul (c := C) (hg.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (.of_forall fun x => by
      change ‖g x * f x‖ ≤ C * ‖f x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))).toLp (fun x => g x * f x)

theorem multiplierAction_ae (g : Circle → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) (f : Hilbert) :
    (multiplierAction g hg C hC f : Circle → ℝ) =ᵐ[volume] fun x => g x * f x :=
  by unfold multiplierAction; exact MemLp.coeFn_toLp _

noncomputable def multiplier (g : Circle → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) : Hilbert →L[ℝ] Hilbert :=
  LinearMap.mkContinuous
    { toFun := multiplierAction g hg C hC
      map_add' f k := by
        apply Lp.ext
        filter_upwards [multiplierAction_ae g hg C hC (f + k),
          multiplierAction_ae g hg C hC f, multiplierAction_ae g hg C hC k,
          Lp.coeFn_add f k, Lp.coeFn_add (multiplierAction g hg C hC f)
            (multiplierAction g hg C hC k)] with x hx hxf hxk hsum hsum'
        simp only [Pi.add_apply] at hsum hsum'
        rw [hx, hsum', hsum, hxf, hxk, mul_add]
      map_smul' c f := by
        apply Lp.ext
        filter_upwards [multiplierAction_ae g hg C hC (c • f),
          multiplierAction_ae g hg C hC f, Lp.coeFn_smul c f,
          Lp.coeFn_smul c (multiplierAction g hg C hC f)] with x hx hxf hsm hsm'
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hsm hsm' ⊢
        rw [hx, hsm', hsm, hxf]
        ring }
    C fun f => Lp.norm_le_mul_norm_of_ae_le_mul <| by
      filter_upwards [multiplierAction_ae g hg C hC f] with x hx
      change ‖multiplierAction g hg C hC f x‖ ≤ C * ‖f x‖
      rw [hx, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem multiplier_ae (g : Circle → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) (f : Hilbert) :
    (multiplier g hg C hC f : Circle → ℝ) =ᵐ[volume] fun x => g x * f x :=
  multiplierAction_ae g hg C hC f

theorem norm_multiplier_le (g : Circle → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂volume, ‖g x‖ ≤ c) : ‖multiplier g hg C hC‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiplier_ae g hg C hC f, h] with x hx hcx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right hcx (norm_nonneg _)

noncomputable def kernel (τ : ℝ) (h : ℝ≥0) (x : Circle) : ℝ :=
  Real.exp (-(h : ℝ) * rate (x - (τ : Circle)))

theorem measurable_kernel (τ : ℝ) (h : ℝ≥0) : Measurable (kernel τ h) := by
  unfold kernel
  exact Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_rate.comp (measurable_id.sub measurable_const)))

theorem norm_kernel_le_one (τ : ℝ) (h : ℝ≥0) (x : Circle) : ‖kernel τ h x‖ ≤ 1 := by
  unfold kernel
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.2) (rate_nonneg _)

noncomputable def semigroup (τ : ℝ) (h : ℝ≥0) : Hilbert →L[ℝ] Hilbert :=
  multiplier (kernel τ h) (measurable_kernel τ h) 1 (norm_kernel_le_one τ h)

theorem semigroup_ae (τ : ℝ) (h : ℝ≥0) (f : Hilbert) :
    (semigroup τ h f : Circle → ℝ) =ᵐ[volume] fun x => kernel τ h x * f x :=
  multiplier_ae _ _ _ _ f

theorem semigroup_norm_le_one (τ : ℝ) (h : ℝ≥0) : ‖semigroup τ h‖ ≤ 1 :=
  norm_multiplier_le _ _ _ _ 1 zero_le_one (.of_forall (norm_kernel_le_one τ h))

theorem semigroup_zero (τ : ℝ) : semigroup τ 0 = ContinuousLinearMap.id ℝ Hilbert := by
  ext f : 1
  apply Lp.ext
  filter_upwards [semigroup_ae τ 0 f] with x hx
  simpa [kernel] using hx

theorem semigroup_add (τ : ℝ) (h k : ℝ≥0) :
    semigroup τ (h + k) = (semigroup τ h).comp (semigroup τ k) := by
  ext f : 1
  apply Lp.ext
  filter_upwards [semigroup_ae τ (h + k) f, semigroup_ae τ k f,
    semigroup_ae τ h (semigroup τ k f)] with x hx hk hh
  change (semigroup τ (h + k) f) x = (semigroup τ h (semigroup τ k f)) x
  rw [hx, hh, hk]
  simp only [kernel, NNReal.coe_add, neg_add, add_mul, Real.exp_add, mul_assoc]


theorem semigroup_commute (τ σ : ℝ) (h k : ℝ≥0) :
    (semigroup τ h).comp (semigroup σ k) = (semigroup σ k).comp (semigroup τ h) := by
  ext f : 1
  apply Lp.ext
  filter_upwards [semigroup_ae σ k f, semigroup_ae τ h f,
    semigroup_ae τ h (semigroup σ k f), semigroup_ae σ k (semigroup τ h f)]
    with x h₁ h₂ h₃ h₄
  change (semigroup τ h (semigroup σ k f)) x = (semigroup σ k (semigroup τ h f)) x
  rw [h₃, h₄, h₁, h₂]
  ring

lemma norm_sq_eq_integral_sq (f : Hilbert) : ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Strong continuity in elapsed time follows by dominated convergence of the squared error. -/
theorem continuous_semigroup_time (τ : ℝ) (f : Hilbert) :
    Continuous fun h : ℝ≥0 => semigroup τ h f := by
  refine continuous_iff_continuousAt.mpr fun h₀ => ?_
  let err : ℝ≥0 → Circle → ℝ :=
    fun h x => ((kernel τ h x - kernel τ h₀ x) * f x) ^ 2
  have hnorm (h : ℝ≥0) :
      ‖semigroup τ h f - semigroup τ h₀ f‖ ^ 2 = ∫ x, err h x := by
    rw [norm_sq_eq_integral_sq]
    apply integral_congr_ae
    filter_upwards [semigroup_ae τ h f, semigroup_ae τ h₀ f,
      Lp.coeFn_sub (semigroup τ h f) (semigroup τ h₀ f)] with x h₁ h₂ h₃
    simp only [Pi.sub_apply] at h₃
    rw [h₃, h₁, h₂]
    dsimp [err]
    ring
  have hb : Integrable (fun x : Circle => 4 * ‖f x‖ ^ 2) volume := by
    exact ((Lp.memLp f).integrable_norm_pow (p := 2) (by decide)).const_mul 4
  have hc : ContinuousAt (fun h => ∫ x, err h x) h₀ := by
    refine continuousAt_of_dominated (F := err) (bound := fun x => 4 * ‖f x‖ ^ 2) ?_ ?_ hb ?_
    · exact .of_forall fun h => (((measurable_kernel τ h).aestronglyMeasurable.sub
        (measurable_kernel τ h₀).aestronglyMeasurable).mul (Lp.aestronglyMeasurable f)).pow 2
    · refine .of_forall fun h => .of_forall fun x => ?_
      have hk : ‖kernel τ h x - kernel τ h₀ x‖ ≤ 2 := by
        linarith [norm_sub_le (kernel τ h x) (kernel τ h₀ x),
          norm_kernel_le_one τ h x, norm_kernel_le_one τ h₀ x]
      change ‖((kernel τ h x - kernel τ h₀ x) * f x) ^ 2‖ ≤ 4 * ‖f x‖ ^ 2
      rw [norm_pow, norm_mul, mul_pow]
      have hk' : ‖kernel τ h x - kernel τ h₀ x‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (kernel τ h x - kernel τ h₀ x)]
      exact mul_le_mul_of_nonneg_right hk' (sq_nonneg _)
    · refine .of_forall fun x => Continuous.continuousAt ?_
      have hk : Continuous fun h : ℝ≥0 => kernel τ h x := by
        unfold kernel
        fun_prop
      exact (((hk.sub continuous_const).mul continuous_const).pow 2)
  have hs (h : ℝ≥0) : ‖semigroup τ h f - semigroup τ h₀ f‖ =
      Real.sqrt (∫ x, err h x) := by
    rw [← hnorm h, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have ht : Tendsto (fun h => ‖semigroup τ h f - semigroup τ h₀ f‖) (𝓝 h₀) (𝓝 0) := by
    rw [show (fun h => ‖semigroup τ h f - semigroup τ h₀ f‖) =
      fun h => Real.sqrt (∫ x, err h x) from funext hs]
    have hh : ContinuousAt (fun h => Real.sqrt (∫ x, err h x)) h₀ :=
      Real.continuous_sqrt.continuousAt.comp hc
    simpa [ContinuousAt, err] using hh
  exact tendsto_iff_norm_sub_tendsto_zero.mpr ht

def shift (τ : ℝ) : C(Circle, Circle) :=
  ⟨fun x => x + (τ : Circle), continuous_id.add continuous_const⟩

theorem continuous_shift : Continuous shift := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun p : ℝ × Circle => p.2 + (p.1 : Circle)
  exact continuous_snd.add ((AddCircle.continuous_mk' 1).comp continuous_fst)

theorem shift_measurePreserving (τ : ℝ) : MeasurePreserving (shift τ) volume volume :=
  measurePreserving_add_right volume (τ : Circle)

noncomputable def translate (τ : ℝ) (f : Hilbert) : Hilbert :=
  Lp.compMeasurePreserving (shift τ) (shift_measurePreserving τ) f

theorem translate_ae (τ : ℝ) (f : Hilbert) :
    (translate τ f : Circle → ℝ) =ᵐ[volume] fun x => f (shift τ x) :=
  Lp.coeFn_compMeasurePreserving f (shift_measurePreserving τ)

theorem continuous_translate : Continuous fun p : ℝ × Hilbert => translate p.1 p.2 :=
  continuous_snd.compMeasurePreservingLp (continuous_shift.comp continuous_fst)
    (fun p => shift_measurePreserving p.1) (by simp)

theorem semigroup_conjugacy (τ : ℝ) (h : ℝ≥0) (f : Hilbert) :
    semigroup τ h f = translate (-τ) (semigroup 0 h (translate τ f)) := by
  apply Lp.ext
  have hg := (shift_measurePreserving (-τ)).quasiMeasurePreserving
  filter_upwards [semigroup_ae τ h f,
    translate_ae (-τ) (semigroup 0 h (translate τ f)),
    hg.ae (semigroup_ae 0 h (translate τ f)), hg.ae (translate_ae τ f)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  have he : shift τ (shift (-τ) x) = x := by
    simp [shift, add_assoc]
  rw [he]
  simp [shift, kernel, sub_eq_add_neg]

/-- Joint strong continuity yields continuity in the compact-open strong topology. -/
theorem continuous_semigroup_pair (f : Hilbert) :
    Continuous fun p : ℝ × ℝ≥0 => semigroup p.1 p.2 f := by
  rw [show (fun p : ℝ × ℝ≥0 => semigroup p.1 p.2 f) =
    fun p => translate (-p.1) (semigroup 0 p.2 (translate p.1 f)) from
      funext fun p => semigroup_conjugacy p.1 p.2 f]
  have hm : Continuous (fun p : ℝ≥0 × Hilbert => semigroup 0 p.1 p.2) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    have hc : ContinuousAt (fun h => semigroup 0 h p.2) p.1 :=
      (continuous_semigroup_time 0 p.2).continuousAt
    have ht := (Metric.continuousAt_iff.mp hc) (ε / 2) (by positivity)
    obtain ⟨δ, hδ, ht⟩ := ht
    refine ⟨min δ (ε / 2), lt_min hδ (by positivity), fun q hq => ?_⟩
    have hq₁ : dist q.1 p.1 < δ := by
      rw [Prod.dist_eq, max_lt_iff] at hq
      exact hq.1.trans_le (min_le_left _ _)
    have hq₂ : dist q.2 p.2 < ε / 2 := by
      rw [Prod.dist_eq, max_lt_iff] at hq
      exact hq.2.trans_le (min_le_right _ _)
    have hcontract : dist (semigroup 0 q.1 q.2) (semigroup 0 q.1 p.2) ≤ dist q.2 p.2 := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact ((semigroup 0 q.1).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (semigroup_norm_le_one 0 q.1))
    exact (dist_triangle _ (semigroup 0 q.1 p.2) _).trans_lt
      (by linarith [ht hq₁])
  exact continuous_translate.comp (continuous_fst.neg.prodMk
    (hm.comp (continuous_snd.prodMk (continuous_translate.comp
      (continuous_fst.prodMk continuous_const)))))

noncomputable def semigroupOrbit (f : Hilbert) (τ : ℝ) : C(ℝ≥0, Hilbert) :=
  ⟨fun h => semigroup τ h f, continuous_semigroup_time τ f⟩

theorem continuous_semigroup_compact_open_strong (f : Hilbert) :
    Continuous (semigroupOrbit f) := by
  exact ContinuousMap.continuous_of_continuous_uncurry _ (continuous_semigroup_pair f)


/-- Applying the jointly strongly continuous contractions to a continuous vector is continuous. -/
theorem continuous_semigroup_apply {X : Type*} [TopologicalSpace X]
    {a : X → ℝ} {b : X → ℝ≥0} {f : X → Hilbert}
    (ha : Continuous a) (hb : Continuous b) (hf : Continuous f) :
    Continuous fun x => semigroup (a x) (b x) (f x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [continuousAt_def]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hfixed : Continuous fun y => semigroup (a y) (b y) (f x) :=
    (continuous_semigroup_pair (f x)).comp (ha.prodMk hb)
  have h₁ : Tendsto (fun y => ‖f y - f x‖) (𝓝 x) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hf.continuousAt
  have h₂ : Tendsto (fun y => ‖semigroup (a y) (b y) (f x) - semigroup (a x) (b x) (f x)‖)
      (𝓝 x) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hfixed.continuousAt
  apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa using h₁.add h₂)
  intro y
  have hcontract : ‖semigroup (a y) (b y) (f y - f x)‖ ≤ ‖f y - f x‖ :=
    ((semigroup (a y) (b y)).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (semigroup_norm_le_one (a y) (b y)))
  calc
    _ ≤ ‖semigroup (a y) (b y) (f y - f x)‖ +
        ‖semigroup (a y) (b y) (f x) - semigroup (a x) (b x) (f x)‖ := by
      rw [map_sub]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add_left hcontract _

end FrozenSemigroupProducts
