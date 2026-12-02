import EvolutionDilation.Counterexample.Translation

open MeasureTheory Filter Topology
open scoped ENNReal

namespace EvolutionDilation

noncomputable section

variable (𝕜 : Type*) [RCLike 𝕜]

/-- `Q`: restriction to `[0, ∞)`. -/
def QL : L2R 𝕜 →L[𝕜] L2R 𝕜 := indL 𝕜 (Set.Ici 0) measurableSet_Ici

theorem coeFn_QL (f : L2R 𝕜) : QL 𝕜 f =ᵐ[volume] (Set.Ici (0 : ℝ)).indicator f :=
  coeFn_indL 𝕜 _ _ f

theorem coeFn_QL_of_ae (f : L2R 𝕜) {g : ℝ → 𝕜} (h : f =ᵐ[volume] g) :
    QL 𝕜 f =ᵐ[volume] (Set.Ici (0 : ℝ)).indicator g :=
  coeFn_indL_of_ae 𝕜 _ _ f h

theorem norm_indL_le (S : Set ℝ) (hS : MeasurableSet S) (f : L2R 𝕜) : ‖indL 𝕜 S hS f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [coeFn_indL 𝕜 S hS f] with y h1
  rw [h1]
  by_cases hy : y ∈ S
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy, norm_zero]
    exact norm_nonneg _

theorem transL_zero (f : L2R 𝕜) : transL 𝕜 0 f = f := by
  apply Lp.ext
  filter_upwards [coeFn_transL 𝕜 0 f] with y h
  rw [h, zero_add]

theorem transL_add (a b : ℝ) (f : L2R 𝕜) : transL 𝕜 (a + b) f = transL 𝕜 a (transL 𝕜 b f) := by
  apply Lp.ext
  filter_upwards [coeFn_transL 𝕜 (a + b) f,
    coeFn_transL_of_ae 𝕜 a (transL 𝕜 b f) (coeFn_transL 𝕜 b f)] with y h1 h2
  rw [h1, h2]
  congr 1
  ring

theorem transL_continuous : Continuous (fun p : ℝ × L2R 𝕜 => transL 𝕜 p.1 p.2) := by
  let g : C(ℝ × L2R 𝕜, C(ℝ, ℝ)) :=
    (ContinuousMap.mk (fun q : ℝ × ℝ => q.1 + q.2) continuous_add).curry.comp ContinuousMap.fst
  have h := Continuous.compMeasurePreservingLp (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) (E := 𝕜) (p := 2) (f := fun z : ℝ × L2R 𝕜 => z.2) (g := g)
    continuous_snd g.continuous (fun z => measurePreserving_add_left volume z.1)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  exact h

theorem QL_idem (f : L2R 𝕜) : QL 𝕜 (QL 𝕜 f) = QL 𝕜 f := by
  apply Lp.ext
  filter_upwards [coeFn_QL_of_ae 𝕜 (QL 𝕜 f) (coeFn_QL 𝕜 f), coeFn_QL 𝕜 f] with y h1 h2
  rw [h1, h2, Set.indicator_indicator, Set.inter_self]

theorem QL_orth (f g : L2R 𝕜) : inner 𝕜 (QL 𝕜 f) (g - QL 𝕜 g) = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [coeFn_QL 𝕜 f, Lp.coeFn_sub g (QL 𝕜 g), coeFn_QL 𝕜 g] with y h1 h2 h3
  rw [Pi.zero_apply, h1, h2, Pi.sub_apply, h3]
  by_cases hy : y ∈ Set.Ici (0 : ℝ)
  · rw [Set.indicator_of_mem hy g, sub_self, inner_zero_right]
  · rw [Set.indicator_of_notMem hy f, inner_zero_left]

theorem coeFn_transL_QL (a : ℝ) (f : L2R 𝕜) :
    transL 𝕜 a (QL 𝕜 f) =ᵐ[volume] fun y => (Set.Ici (0 : ℝ)).indicator f (a + y) :=
  coeFn_transL_of_ae 𝕜 a (QL 𝕜 f) (coeFn_QL 𝕜 f)

theorem QL_incoming (a : ℝ) (ha : a ≤ 0) (f : L2R 𝕜) :
    QL 𝕜 (transL 𝕜 a (QL 𝕜 f)) = transL 𝕜 a (QL 𝕜 f) := by
  apply Lp.ext
  filter_upwards [coeFn_transL_QL 𝕜 a f,
    coeFn_QL_of_ae 𝕜 _ (coeFn_transL_QL 𝕜 a f)] with y h1 h2
  rw [h2, h1]
  by_cases hy : y ∈ Set.Ici (0 : ℝ)
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy]
    have hy' : y < 0 := not_le.mp hy
    have hay : a + y ∉ Set.Ici (0 : ℝ) := fun h => by
      have := Set.mem_Ici.mp h
      linarith
    exact (Set.indicator_of_notMem hay f).symm

theorem QL_outgoing (a : ℝ) (ha : 0 ≤ a) (f : L2R 𝕜) :
    QL 𝕜 (transL 𝕜 a (QL 𝕜 f)) = QL 𝕜 (transL 𝕜 a f) := by
  apply Lp.ext
  filter_upwards [coeFn_QL_of_ae 𝕜 _ (coeFn_transL_QL 𝕜 a f),
    coeFn_QL_of_ae 𝕜 _ (coeFn_transL 𝕜 a f)] with y h1 h2
  rw [h1, h2]
  by_cases hy : y ∈ Set.Ici (0 : ℝ)
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    have hay : a + y ∈ Set.Ici (0 : ℝ) := add_nonneg ha hy
    exact Set.indicator_of_mem hay f
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]

/-- `Q U(a) = U(a) 1_{[a, ∞)}`. -/
theorem QL_transL (a : ℝ) (f : L2R 𝕜) :
    QL 𝕜 (transL 𝕜 a f) = transL 𝕜 a (indL 𝕜 (Set.Ici a) measurableSet_Ici f) := by
  apply Lp.ext
  filter_upwards [coeFn_QL_of_ae 𝕜 _ (coeFn_transL 𝕜 a f),
    coeFn_transL_of_ae 𝕜 a _ (coeFn_indL 𝕜 (Set.Ici a) measurableSet_Ici f)] with y h1 h2
  rw [h1, h2]
  by_cases hy : y ∈ Set.Ici (0 : ℝ)
  · rw [Set.indicator_of_mem hy]
    have hay : a + y ∈ Set.Ici a := Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hy])
    exact (Set.indicator_of_mem hay f).symm
  · rw [Set.indicator_of_notMem hy]
    have hy' : y < 0 := not_le.mp hy
    have hay : a + y ∉ Set.Ici a := fun h => by
      have := Set.mem_Ici.mp h
      linarith
    exact (Set.indicator_of_notMem hay f).symm

end

end EvolutionDilation

/-! Translations and the projection onto the nonnegative half-line. -/
