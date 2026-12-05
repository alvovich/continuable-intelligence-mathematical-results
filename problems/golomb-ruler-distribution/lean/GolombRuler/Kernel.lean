import GolombRuler.Statement

/-!
# The basic inequality

The number line is cut into cells of length `h`, and the element `a` of a ruler is the cell
`(a h, (a + 1) h]`. A window is moved over the cells, and the result is tested against a table by
the Cauchy–Schwarz inequality.
-/

set_option autoImplicit false

open MeasureTheory Finset

open scoped NNReal ENNReal

namespace GolombRuler

section CauchySchwarz

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The Cauchy–Schwarz inequality. -/
theorem lintegral_mul_sq_le {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ^ 2 ∂μ) * ∫⁻ a, g a ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  have h2 := pow_le_pow_left' h 2
  refine h2.trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num

end CauchySchwarz

section Cells

/-- The mass of the window in the cell with the number `d`, seen from `z`. -/
noncomputable def cell (w : ℝ → ℝ≥0∞) (h : ℝ) (d : ℤ) (z : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Set.Ioc (d • h) ((d + 1) • h), w (x - z)

variable {w : ℝ → ℝ≥0∞} {h : ℝ}

theorem cell_eq (d : ℤ) (z : ℝ) : cell w h d z =
    ∫⁻ x, (Set.Ioc (d • h) ((d + 1) • h)).indicator (fun x => w (x - z)) x :=
  (lintegral_indicator measurableSet_Ioc _).symm

theorem volume_cell (d : ℤ) : volume (Set.Ioc (d • h) ((d + 1) • h)) = ENNReal.ofReal h := by
  rw [Real.volume_Ioc, add_smul, one_smul, add_sub_cancel_left]

/-- The cells cover the line. -/
theorem tsum_cell (hh : 0 < h) (hw : ∫⁻ x, w x = 1) (z : ℝ) : ∑' d : ℤ, cell w h d z = 1 := by
  unfold cell
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) (Set.pairwise_disjoint_Ioc_zsmul h),
    iUnion_Ioc_zsmul hh, setLIntegral_univ, lintegral_sub_right_eq_self w z, hw]

/-- A shift of the cell. -/
theorem cell_shift (c d : ℤ) (z : ℝ) : cell w h (d + c) (z + c • h) = cell w h d z := by
  rw [cell_eq, cell_eq, ← lintegral_add_right_eq_self _ (c • h)]
  refine lintegral_congr fun x => ?_
  have hmem : x + c • h ∈ Set.Ioc ((d + c) • h) ((d + c + 1) • h) ↔
      x ∈ Set.Ioc (d • h) ((d + 1) • h) := by
    simp only [Set.mem_Ioc, zsmul_eq_mul]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases hx : x ∈ Set.Ioc (d • h) ((d + 1) • h)
  · rw [Set.indicator_of_mem (hmem.2 hx), Set.indicator_of_mem hx, add_sub_add_right_eq_sub]
  · rw [Set.indicator_of_notMem (fun h => hx (hmem.1 h)), Set.indicator_of_notMem hx]

theorem measurable_cell (hm : Measurable w) (d : ℤ) : Measurable (cell w h d) := by
  unfold cell
  have hf : Measurable fun p : ℝ × ℝ => w (p.2 - p.1) :=
    hm.comp (measurable_snd.sub measurable_fst)
  exact hf.lintegral_prod_right'

/-- The integral of a function of the cell. -/
theorem lintegral_cell_aux {f : ℝ → ℝ≥0∞} (hf : Measurable f) (d : ℤ) :
    ∫⁻ z, ∫⁻ x in Set.Ioc (d • h) ((d + 1) • h), f (x - z) = ENNReal.ofReal h * ∫⁻ x, f x := by
  have hg : Measurable fun p : ℝ × ℝ => f (p.2 - p.1) :=
    hf.comp (measurable_snd.sub measurable_fst)
  rw [lintegral_lintegral_swap hg.aemeasurable]
  simp_rw [lintegral_sub_left_eq_self f]
  rw [lintegral_const, Measure.restrict_apply_univ, volume_cell, mul_comm]

theorem lintegral_cell (hm : Measurable w) (hw : ∫⁻ x, w x = 1) (d : ℤ) :
    ∫⁻ z, cell w h d z = ENNReal.ofReal h := by
  unfold cell
  rw [lintegral_cell_aux hm, hw, mul_one]

/-- The square of the mass in a cell. -/
theorem lintegral_cell_sq (hm : Measurable w) (d : ℤ) :
    ∫⁻ z, cell w h d z ^ 2 ≤ ENNReal.ofReal h ^ 2 * ∫⁻ x, w x ^ 2 := by
  have h1 : ∀ z, cell w h d z ^ 2 ≤
      (∫⁻ x in Set.Ioc (d • h) ((d + 1) • h), w (x - z) ^ 2) * ENNReal.ofReal h := by
    intro z
    have hf : Measurable fun x : ℝ => w (x - z) := hm.comp (measurable_id.sub_const z)
    have := lintegral_mul_sq_le (μ := volume.restrict (Set.Ioc (d • h) ((d + 1) • h)))
      hf.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
    unfold cell
    simpa only [mul_one, one_pow, lintegral_const, Measure.restrict_apply_univ, volume_cell,
      one_mul] using this
  refine (lintegral_mono h1).trans ?_
  have hf : Measurable fun x : ℝ => w x ^ 2 := hm.pow_const 2
  have hg : Measurable fun z : ℝ => ∫⁻ x in Set.Ioc (d • h) ((d + 1) • h), w (x - z) ^ 2 := by
    have : Measurable fun p : ℝ × ℝ => w (p.2 - p.1) ^ 2 :=
      hf.comp (measurable_snd.sub measurable_fst)
    exact this.lintegral_prod_right'
  rw [lintegral_mul_const _ hg, lintegral_cell_aux hf, sq]
  exact le_of_eq (by ring)

/-- The correlation of two cells. -/
noncomputable def corr (w : ℝ → ℝ≥0∞) (h : ℝ) (d : ℤ) : ℝ≥0∞ :=
  ∫⁻ z, cell w h d z * cell w h 0 z

theorem corr_sub (a b : ℤ) : ∫⁻ z, cell w h a z * cell w h b z = corr w h (a - b) := by
  unfold corr
  rw [← lintegral_add_right_eq_self _ (b • h)]
  refine lintegral_congr fun z => ?_
  have h1 := cell_shift (w := w) (h := h) b (a - b) z
  have h2 := cell_shift (w := w) (h := h) b 0 z
  rw [sub_add_cancel] at h1
  rw [zero_add] at h2
  rw [h1, h2]

theorem tsum_corr (hh : 0 < h) (hm : Measurable w) (hw : ∫⁻ x, w x = 1) :
    ∑' d : ℤ, corr w h d = ENNReal.ofReal h := by
  unfold corr
  rw [← lintegral_tsum (f := fun (d : ℤ) z => cell w h d z * cell w h 0 z) fun d =>
    ((measurable_cell hm d).mul (measurable_cell hm 0)).aemeasurable]
  simp_rw [ENNReal.tsum_mul_right, tsum_cell hh hw, one_mul]
  exact lintegral_cell hm hw 0

end Cells

/-- The number of representations of a nonzero integer as a difference. -/
theorem card_diff_le {γ : ℕ} {A : Finset ℤ} (hA : IsGolomb γ A) {d : ℤ} (hd : d ≠ 0) :
    #{p ∈ A ×ˢ A | p.1 - p.2 = d} ≤ γ := by
  rcases lt_or_gt_of_ne hd with h | h
  · refine le_trans (le_of_eq ?_) (hA (-d) (by omega))
    refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro p hp
      simp only [mem_filter, mem_product] at hp
      exact ⟨(p.2, p.1), by
        simp only [mem_filter, mem_product]
        exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩, rfl⟩
  · exact hA d h

theorem card_diff_zero (A : Finset ℤ) : #{p ∈ A ×ˢ A | p.1 - p.2 = 0} = #A := by
  symm
  refine card_bij (fun a _ => (a, a)) ?_ ?_ ?_
  · intro a ha
    simp [ha]
  · intro a _ b _ h
    exact (Prod.mk.inj h).1
  · intro p hp
    simp only [mem_filter, mem_product] at hp
    exact ⟨p.1, hp.1.1, Prod.ext rfl (by simp only; omega)⟩

/-- The square of the sum of the masses in the cells of a ruler. -/
theorem lintegral_sum_sq {γ : ℕ} {A : Finset ℤ} (hA : IsGolomb γ A) (hk : γ ≤ #A)
    {w : ℝ → ℝ≥0∞} {h : ℝ} (hh : 0 < h) (hm : Measurable w) (hw : ∫⁻ x, w x = 1) :
    ∫⁻ z, (∑ a ∈ A, cell w h a z) ^ 2 ≤
      ((#A - γ : ℕ) : ℝ≥0∞) * (ENNReal.ofReal h ^ 2 * ∫⁻ x, w x ^ 2) +
        (γ : ℝ≥0∞) * ENNReal.ofReal h := by
  have h1 : ∫⁻ z, (∑ a ∈ A, cell w h a z) ^ 2 = ∑ p ∈ A ×ˢ A, corr w h (p.1 - p.2) := by
    simp_rw [sq, sum_mul_sum, ← sum_product']
    rw [lintegral_finsetSum (f := fun (p : ℤ × ℤ) z => cell w h p.1 z * cell w h p.2 z) _
      fun p _ => (measurable_cell hm p.1).mul (measurable_cell hm p.2)]
    exact sum_congr rfl fun p _ => corr_sub p.1 p.2
  have h0 : corr w h 0 ≤ ENNReal.ofReal h ^ 2 * ∫⁻ x, w x ^ 2 := by
    refine le_trans (le_of_eq ?_) (lintegral_cell_sq (w := w) (h := h) hm 0)
    unfold corr
    simp_rw [sq]
  rw [h1, sum_comp (corr w h) fun p : ℤ × ℤ => p.1 - p.2]
  set D := (A ×ˢ A).image fun p => p.1 - p.2
  have h2 : ∀ d ∈ D, #{p ∈ A ×ˢ A | p.1 - p.2 = d} • corr w h d ≤
      (if d = 0 then ((#A - γ : ℕ) : ℝ≥0∞) * corr w h 0 else 0) + (γ : ℝ≥0∞) * corr w h d := by
    intro d _
    rw [nsmul_eq_mul]
    by_cases hd : d = 0
    · subst hd
      rw [card_diff_zero, if_pos rfl, ← add_mul]
      gcongr
      rw [← Nat.cast_add, Nat.sub_add_cancel hk]
    · rw [if_neg hd, zero_add]
      gcongr
      exact card_diff_le hA hd
  refine (sum_le_sum h2).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  gcongr
  · rw [sum_ite_eq']
    split_ifs
    · gcongr
    · exact zero_le
  · rw [← tsum_corr hh hm hw]
    exact ENNReal.sum_le_tsum D

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem measurable_shift {w : Ω → ℝ → ℝ≥0∞} (hw : Measurable (Function.uncurry w)) :
    Measurable fun p : (Ω × ℝ) × ℝ => w p.1.1 (p.2 - p.1.2) :=
  hw.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_snd.sub (measurable_snd.comp measurable_fst)))

theorem measurable_cell_prod {w : Ω → ℝ → ℝ≥0∞} (hw : Measurable (Function.uncurry w)) (h : ℝ)
    (d : ℤ) : Measurable fun p : Ω × ℝ => cell (w p.1) h d p.2 :=
  (measurable_shift hw).lintegral_prod_right'

/-- The test of a cell against a table. -/
theorem lintegral_test {w T : Ω → ℝ → ℝ≥0∞} (hw : Measurable (Function.uncurry w))
    (hT : Measurable (Function.uncurry T)) (h : ℝ) (a : ℤ) :
    ∫⁻ x in Set.Ioc (a • h) ((a + 1) • h), ∫⁻ ω, ∫⁻ y, w ω y * T ω (x - y) ∂volume ∂P =
      ∫⁻ ω, ∫⁻ z, T ω z * cell (w ω) h a z ∂volume ∂P := by
  have e1 : ∀ (x : ℝ) (ω : Ω), ∫⁻ y, w ω y * T ω (x - y) = ∫⁻ z, T ω z * w ω (x - z) := by
    intro x ω
    rw [← lintegral_sub_left_eq_self (fun z => T ω z * w ω (x - z)) x]
    refine lintegral_congr fun y => ?_
    rw [sub_sub_cancel, mul_comm]
  simp_rw [e1]
  have hj : Measurable fun p : (ℝ × Ω) × ℝ => T p.1.2 p.2 * w p.1.2 (p.1.1 - p.2) :=
    (hT.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
      (hw.comp ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_fst).sub measurable_snd)))
  have hj2 : Measurable fun p : ℝ × Ω => ∫⁻ z, T p.2 z * w p.2 (p.1 - z) :=
    hj.lintegral_prod_right'
  rw [lintegral_lintegral_swap hj2.aemeasurable]
  refine lintegral_congr fun ω => ?_
  have hT' : Measurable (T ω) := hT.of_uncurry_left
  have hw' : Measurable (w ω) := hw.of_uncurry_left
  have hj3 : Measurable fun p : ℝ × ℝ => T ω p.2 * w ω (p.1 - p.2) :=
    (hT'.comp measurable_snd).mul (hw'.comp (measurable_fst.sub measurable_snd))
  rw [lintegral_lintegral_swap hj3.aemeasurable]
  refine lintegral_congr fun z => ?_
  exact lintegral_const_mul (f := fun x => w ω (x - z)) (T ω z)
    (hw'.comp (measurable_id.sub_const z))

/-- The basic inequality. -/
theorem basic {γ : ℕ} {A : Finset ℤ} (hA : IsGolomb γ A) (hk : γ ≤ #A) {h : ℝ} (hh : 0 < h)
    {w T : Ω → ℝ → ℝ≥0∞} (hw : Measurable (Function.uncurry w))
    (hT : Measurable (Function.uncurry T)) (hw1 : ∀ ω, ∫⁻ x, w ω x = 1) (m : ℤ → ℝ≥0∞)
    (hm : ∀ a ∈ A, ∀ x ∈ Set.Ioo (a • h) ((a + 1) • h),
      m a ≤ ∫⁻ ω, ∫⁻ y, w ω y * T ω (x - y) ∂volume ∂P) :
    (ENNReal.ofReal h * ∑ a ∈ A, m a) ^ 2 ≤
      (((#A - γ : ℕ) : ℝ≥0∞) * (ENNReal.ofReal h ^ 2 * ∫⁻ ω, ∫⁻ x, w ω x ^ 2 ∂volume ∂P) +
        (γ : ℝ≥0∞) * ENNReal.ofReal h) * ∫⁻ ω, ∫⁻ x, T ω x ^ 2 ∂volume ∂P := by
  have hcell := fun d => measurable_cell_prod hw h d
  have hsum : Measurable fun p : Ω × ℝ => ∑ a ∈ A, cell (w p.1) h a p.2 :=
    Finset.measurable_sum _ fun a _ => hcell a
  have h1 : ENNReal.ofReal h * ∑ a ∈ A, m a ≤
      ∫⁻ p, Function.uncurry T p * ∑ a ∈ A, cell (w p.1) h a p.2 ∂(P.prod volume) := by
    simp_rw [mul_sum]
    rw [lintegral_finsetSum (f := fun (a : ℤ) (p : Ω × ℝ) =>
      Function.uncurry T p * cell (w p.1) h a p.2) _ fun a _ => hT.mul (hcell a)]
    refine sum_le_sum fun a ha => ?_
    have e2 : ∫⁻ p, Function.uncurry T p * cell (w p.1) h a p.2 ∂(P.prod volume) =
        ∫⁻ ω, ∫⁻ z, T ω z * cell (w ω) h a z ∂volume ∂P :=
      lintegral_prod (fun p : Ω × ℝ => Function.uncurry T p * cell (w p.1) h a p.2)
        (hT.mul (hcell a)).aemeasurable
    rw [e2, ← lintegral_test (P := P) hw hT h a, ← setLIntegral_congr Ioo_ae_eq_Ioc]
    calc ENNReal.ofReal h * m a = ∫⁻ _ in Set.Ioo (a • h) ((a + 1) • h), m a := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, add_smul, one_smul,
            add_sub_cancel_left, mul_comm]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo fun x hx => hm a ha x hx
  have h2 : ∫⁻ p, (∑ a ∈ A, cell (w p.1) h a p.2) ^ 2 ∂(P.prod volume) ≤
      ((#A - γ : ℕ) : ℝ≥0∞) * (ENNReal.ofReal h ^ 2 * ∫⁻ ω, ∫⁻ x, w ω x ^ 2 ∂volume ∂P) +
        (γ : ℝ≥0∞) * ENNReal.ofReal h := by
    rw [lintegral_prod _ (hsum.pow_const 2).aemeasurable]
    have hsq : Measurable fun ω => ∫⁻ x, w ω x ^ 2 :=
      Measurable.lintegral_prod_right' (f := fun p : Ω × ℝ => w p.1 p.2 ^ 2) (hw.pow_const 2)
    calc ∫⁻ ω, ∫⁻ z, (∑ a ∈ A, cell (w ω) h a z) ^ 2 ∂volume ∂P
        ≤ ∫⁻ ω, (((#A - γ : ℕ) : ℝ≥0∞) * (ENNReal.ofReal h ^ 2 * ∫⁻ x, w ω x ^ 2) +
            (γ : ℝ≥0∞) * ENNReal.ofReal h) ∂P :=
          lintegral_mono fun ω => lintegral_sum_sq hA hk hh hw.of_uncurry_left (hw1 ω)
      _ = _ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ (hsq.const_mul _), lintegral_const_mul _ hsq]
  have h3 := lintegral_mul_sq_le (μ := P.prod volume) hT.aemeasurable hsum.aemeasurable
  have h4 : ∫⁻ p, Function.uncurry T p ^ 2 ∂(P.prod volume) =
      ∫⁻ ω, ∫⁻ x, T ω x ^ 2 ∂volume ∂P := lintegral_prod _ (hT.pow_const 2).aemeasurable
  rw [h4, mul_comm] at h3
  exact (pow_le_pow_left' h1 2).trans (h3.trans (by gcongr))

/-- The basic inequality with real bounds. -/
theorem basic_real {γ : ℕ} {A : Finset ℤ} (hA : IsGolomb γ A) (hk : γ ≤ #A) {h : ℝ} (hh : 0 < h)
    {w T : Ω → ℝ → ℝ≥0∞} (hw : Measurable (Function.uncurry w))
    (hT : Measurable (Function.uncurry T)) (hw1 : ∀ ω, ∫⁻ x, w ω x = 1) {m : ℤ → ℝ}
    (hm0 : ∀ a ∈ A, 0 ≤ m a) (hm : ∀ a ∈ A, ∀ x ∈ Set.Ioo (a • h) ((a + 1) • h),
      ENNReal.ofReal (m a) ≤ ∫⁻ ω, ∫⁻ y, w ω y * T ω (x - y) ∂volume ∂P)
    {β V : ℝ} (hβ : 0 ≤ β) (hV : 0 ≤ V)
    (hwβ : ∫⁻ ω, ∫⁻ x, w ω x ^ 2 ∂volume ∂P ≤ ENNReal.ofReal β)
    (hTV : ∫⁻ ω, ∫⁻ x, T ω x ^ 2 ∂volume ∂P ≤ ENNReal.ofReal V) :
    h * (∑ a ∈ A, m a) ^ 2 ≤ ((#A - γ) * (h * β) + γ) * V := by
  have key := basic hA hk hh hw hT hw1 (fun a => ENNReal.ofReal (m a)) hm
  have hk' : ((#A - γ : ℕ) : ℝ) = #A - γ := Nat.cast_sub hk
  have hk0 : (0 : ℝ) ≤ #A - γ := by rw [← hk']; positivity
  have key2 : ENNReal.ofReal ((h * ∑ a ∈ A, m a) ^ 2) ≤
      ENNReal.ofReal (((#A - γ) * (h ^ 2 * β) + γ * h) * V) := by
    have hsum : 0 ≤ ∑ a ∈ A, m a := sum_nonneg hm0
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul hh.le,
      ENNReal.ofReal_sum_of_nonneg hm0]
    refine key.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hk0, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hh.le,
      ENNReal.ofReal_mul (by positivity), ← hk', ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    gcongr
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at key2
  have : h * (h * (∑ a ∈ A, m a) ^ 2) ≤ h * (((#A - γ) * (h * β) + γ) * V) := by
    calc h * (h * (∑ a ∈ A, m a) ^ 2) = (h * ∑ a ∈ A, m a) ^ 2 := by ring
      _ ≤ _ := key2
      _ = _ := by ring
  exact le_of_mul_le_mul_left this hh

end Main

end GolombRuler
