import Isoholonomic.Frames.ExactMinimum.MeasureModulus

open Filter MeasureTheory
open scoped ENNReal Topology

namespace IsoholonomicDirectMinimizer

variable {T E A : Type*} [MeasurableSpace T] {μ : Measure T}
variable [NormedAddCommGroup E]
variable {s : Set T}

private theorem indicator_memL1 (hs : MeasurableSet s) (hμs : μ s ≠ ⊤)
    (u : Lp E 2 (μ.restrict s)) :
    MemLp (s.indicator u) 1 μ := by
  let : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hμs
  exact (memLp_indicator_iff_restrict hs).mpr
    (memLp_one_iff_integrable.mpr ((Lp.memLp u).integrable (by norm_num)))

private noncomputable def zeroExtendToL1 (hs : MeasurableSet s) (hμs : μ s ≠ ⊤)
    (u : Lp E 2 (μ.restrict s)) : Lp E 1 μ :=
  (indicator_memL1 hs hμs u).toLp (s.indicator u)

private theorem zeroExtendToL1_ae (hs : MeasurableSet s) (hμs : μ s ≠ ⊤)
    (u : Lp E 2 (μ.restrict s)) :
    zeroExtendToL1 hs hμs u =ᵐ[μ] s.indicator u :=
  MemLp.coeFn_toLp _

private theorem norm_zeroExtendToL1_le (hs : MeasurableSet s) (hμs : μ s ≠ ⊤)
    (u : Lp E 2 (μ.restrict s)) :
    ‖zeroExtendToL1 hs hμs u‖ ≤ Real.sqrt (μ.real s) * ‖u‖ := by
  let : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hμs
  have hnorm : (∫ t, ‖zeroExtendToL1 hs hμs u t‖ ∂μ) =
      ∫ t, ‖u t‖ ∂μ.restrict s := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [zeroExtendToL1_ae hs hμs u] with t ht
    by_cases ht' : t ∈ s <;> simp [ht, ht']
  have hmeasure : (μ.restrict s).real Set.univ = μ.real s := by
    rw [measureReal_def, Measure.restrict_apply_univ, measureReal_def]
  rw [L1.norm_eq_integral_norm, hnorm, ← hmeasure]
  simpa using integral_norm_L2_le u Set.univ MeasurableSet.univ

variable [NormedSpace ℝ E]

/-- Zero extension from square-integrable controls on a finite measurable subset to ambient
integrable controls. The bound is the square root of the measure of the subset. -/
noncomputable def zeroExtendL2ToL1 (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) :
    Lp E 2 (μ.restrict s) →L[ℝ] Lp E 1 μ :=
  LinearMap.mkContinuous
    { toFun := zeroExtendToL1 hs hμs
      map_add' := by
        intro u v
        apply Lp.ext
        have huv := (ae_restrict_iff' hs).mp (Lp.coeFn_add u v)
        filter_upwards [zeroExtendToL1_ae hs hμs (u + v), zeroExtendToL1_ae hs hμs u,
          zeroExtendToL1_ae hs hμs v, huv,
          Lp.coeFn_add (zeroExtendToL1 hs hμs u) (zeroExtendToL1 hs hμs v)] with t hsum hu hv
            hadd hout
        change (zeroExtendToL1 hs hμs u + zeroExtendToL1 hs hμs v) t =
          zeroExtendToL1 hs hμs u t + zeroExtendToL1 hs hμs v t at hout
        rw [hsum, hout, hu, hv]
        by_cases ht : t ∈ s
        · simpa [ht] using hadd ht
        · simp [ht]
      map_smul' := by
        intro c u
        apply Lp.ext
        have hcu := (ae_restrict_iff' hs).mp (Lp.coeFn_smul c u)
        filter_upwards [zeroExtendToL1_ae hs hμs (c • u), zeroExtendToL1_ae hs hμs u, hcu,
          Lp.coeFn_smul c (zeroExtendToL1 hs hμs u)] with t hsmul hu hmul hout
        change (c • zeroExtendToL1 hs hμs u) t = c • zeroExtendToL1 hs hμs u t at hout
        change zeroExtendToL1 hs hμs (c • u) t = (c • zeroExtendToL1 hs hμs u) t
        rw [hsmul, hout, hu]
        by_cases ht : t ∈ s
        · simpa [ht] using hmul ht
        · simp [ht] }
    (Real.sqrt (μ.real s)) (norm_zeroExtendToL1_le hs hμs)

theorem zeroExtendL2ToL1_ae (hs : MeasurableSet s) (hμs : μ s ≠ ⊤)
    (u : Lp E 2 (μ.restrict s)) :
    zeroExtendL2ToL1 hs hμs u =ᵐ[μ] s.indicator u :=
  zeroExtendToL1_ae hs hμs u

theorem norm_zeroExtendL2ToL1_le (hs : MeasurableSet s) (hμs : μ s ≠ ⊤)
    (u : Lp E 2 (μ.restrict s)) :
    ‖zeroExtendL2ToL1 hs hμs u‖ ≤ Real.sqrt (μ.real s) * ‖u‖ :=
  norm_zeroExtendToL1_le hs hμs u

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Apply a continuous real-linear coupling map after zero-extending the interval control. -/
noncomputable def coupleAndExtend (L : E →L[ℝ] A) (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) :
    Lp E 2 (μ.restrict s) →L[ℝ] Lp A 1 μ :=
  (L.compLpL 1 μ).comp (zeroExtendL2ToL1 hs hμs)

theorem coupleAndExtend_ae (L : E →L[ℝ] A) (hs : MeasurableSet s) (hμs : μ s ≠ ⊤)
    (u : Lp E 2 (μ.restrict s)) :
    coupleAndExtend L hs hμs u =ᵐ[μ] s.indicator (fun t => L (u t)) := by
  change L.compLpL 1 μ (zeroExtendL2ToL1 hs hμs u) =ᵐ[μ] s.indicator (fun t => L (u t))
  filter_upwards [L.coeFn_compLpL (zeroExtendL2ToL1 hs hμs u),
    zeroExtendL2ToL1_ae hs hμs u] with t hL ht
  rw [hL, ht]
  by_cases h : t ∈ s <;> simp [h]


theorem coupleAndExtend_ae_restrict (L : E →L[ℝ] A) (hs : MeasurableSet s) (hμs : μ s ≠ ⊤)
    (u : Lp E 2 (μ.restrict s)) :
    coupleAndExtend L hs hμs u =ᵐ[μ.restrict s] fun t => L (u t) := by
  apply (ae_restrict_iff' hs).mpr
  filter_upwards [coupleAndExtend_ae L hs hμs u] with t ht hts
  simpa [Set.indicator_of_mem hts] using ht

theorem norm_coupleAndExtend_le (L : E →L[ℝ] A) (hs : MeasurableSet s) (hμs : μ s ≠ ⊤)
    (u : Lp E 2 (μ.restrict s)) :
    ‖coupleAndExtend L hs hμs u‖ ≤ ‖L‖ * Real.sqrt (μ.real s) * ‖u‖ := by
  calc
    _ ≤ ‖L‖ * ‖zeroExtendL2ToL1 hs hμs u‖ := L.norm_compLp_le _
    _ ≤ ‖L‖ * (Real.sqrt (μ.real s) * ‖u‖) :=
      mul_le_mul_of_nonneg_left (norm_zeroExtendL2ToL1_le hs hμs u) (norm_nonneg L)
    _ = _ := (mul_assoc _ _ _).symm

end IsoholonomicDirectMinimizer

#print axioms IsoholonomicDirectMinimizer.zeroExtendL2ToL1_ae
#print axioms IsoholonomicDirectMinimizer.norm_zeroExtendL2ToL1_le
#print axioms IsoholonomicDirectMinimizer.coupleAndExtend_ae
#print axioms IsoholonomicDirectMinimizer.coupleAndExtend_ae_restrict
#print axioms IsoholonomicDirectMinimizer.norm_coupleAndExtend_le
