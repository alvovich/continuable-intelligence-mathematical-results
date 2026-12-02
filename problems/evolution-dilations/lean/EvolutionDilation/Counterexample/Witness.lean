/-
The explicit translation witness for Theorem 3 of the note: translation on `L²(ℝ)` with the
restriction to `[0, ∞)`, a contractive evolution family, jointly strongly continuous on the time
triangle. Its lack of an exact strongly continuous factorization through a reflexive Banach space
is `witness_no_reflexive_factorization` in `EvolutionDilation.ReflexiveObstruction`.
-/
import EvolutionDilation.Counterexample.IncomingFamily
import EvolutionDilation.Counterexample.Projection

open MeasureTheory Filter Topology
open scoped ENNReal

namespace EvolutionDilation

noncomputable section

universe u

variable (𝕜 : Type*) [RCLike 𝕜]

/-- `Q U(a) f → 0` as `a → +∞`: the mass of `f` on `[a, ∞)` vanishes. -/
theorem QL_vanish (f : L2R 𝕜) : Tendsto (fun a : ℝ => QL 𝕜 (transL 𝕜 a f)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact half_pos hε
  obtain ⟨g, hcs, hfg, -, hgmem⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hε2
  set gL : L2R 𝕜 := hgmem.toLp g with hgL
  have hnorm : ‖f - gL‖ ≤ ε / 2 := by
    rw [Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal (le_of_lt (half_pos hε)) ?_
    have hae : ⇑(f - gL) =ᵐ[volume] ⇑f - g := by
      filter_upwards [Lp.coeFn_sub f gL, hgmem.coeFn_toLp] with y h1 h2
      rw [h1, Pi.sub_apply, Pi.sub_apply, h2]
    rw [eLpNorm_congr_ae hae]
    exact hfg
  obtain ⟨R, hR⟩ := hcs.isCompact.bddAbove
  refine ⟨R + 1, fun a ha => ?_⟩
  have hzero : indL 𝕜 (Set.Ici a) measurableSet_Ici gL = 0 := by
    apply Lp.ext
    filter_upwards [coeFn_indL_of_ae 𝕜 (Set.Ici a) measurableSet_Ici gL hgmem.coeFn_toLp,
      Lp.coeFn_zero 𝕜 2 (volume : Measure ℝ)] with y h1 h2
    rw [h1, h2, Pi.zero_apply]
    by_cases hy : y ∈ Set.Ici a
    · rw [Set.indicator_of_mem hy]
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have h3 := hR hmem
      have h4 := Set.mem_Ici.mp hy
      linarith
    · exact Set.indicator_of_notMem hy g
  have hsplit : indL 𝕜 (Set.Ici a) measurableSet_Ici f
      = indL 𝕜 (Set.Ici a) measurableSet_Ici (f - gL) := by
    rw [map_sub, hzero, sub_zero]
  rw [dist_zero_right, QL_transL, norm_transL, hsplit]
  calc ‖indL 𝕜 (Set.Ici a) measurableSet_Ici (f - gL)‖ ≤ ‖f - gL‖ := norm_indL_le 𝕜 _ _ _
    _ ≤ ε / 2 := hnorm
    _ < ε := half_lt_self hε

/-- Translation on `L²(ℝ)` with the restriction to `[0, ∞)` is incoming data. -/
def witnessData : IncomingData 𝕜 (L2R 𝕜) where
  U := transL 𝕜
  Q := QL 𝕜
  U_zero := transL_zero 𝕜
  U_add := transL_add 𝕜
  U_norm := norm_transL 𝕜
  U_cont := transL_continuous 𝕜
  Q_idem := QL_idem 𝕜
  Q_orth := QL_orth 𝕜
  incoming := QL_incoming 𝕜
  outgoing := QL_outgoing 𝕜
  vanish := QL_vanish 𝕜

/-- The witness: for `0 < s ≤ t`,
`T (t, s) = U(log t) ((1 - Q) U(-log t) + Q U(-log s))`; `T (t, 0) = U(log t) (1 - Q) U(-log t)`
for `t > 0`; `T (0, 0) = 1`. -/
def witness : ℝ → ℝ → L2R 𝕜 →L[𝕜] L2R 𝕜 := (witnessData 𝕜).T

theorem volume_Icc_zero_one_ne_top : (volume : Measure ℝ) (Set.Icc 0 1) ≠ ∞ := by
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

/-- The indicator of `[0, 1]` as an element of `L²(ℝ)`. -/
def bump : L2R 𝕜 :=
  indicatorConstLp 2 (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) volume_Icc_zero_one_ne_top (1 : 𝕜)

theorem QL_bump : QL 𝕜 (bump 𝕜) = bump 𝕜 := by
  apply Lp.ext
  have hb : bump 𝕜 =ᵐ[volume] (Set.Icc (0 : ℝ) 1).indicator fun _ => (1 : 𝕜) :=
    indicatorConstLp_coeFn
  filter_upwards [coeFn_QL_of_ae 𝕜 (bump 𝕜) hb, hb] with y h1 h2
  rw [h1, h2]
  by_cases hy : y ∈ Set.Ici (0 : ℝ)
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy]
    have hy' : y ∉ Set.Icc (0 : ℝ) 1 := fun h => hy h.1
    exact (Set.indicator_of_notMem hy' _).symm

theorem bump_ne_zero : bump 𝕜 ≠ 0 := by
  intro h
  have hn : ‖bump 𝕜‖ = 1 := by
    rw [bump, norm_indicatorConstLp (by norm_num) (by norm_num), measureReal_def,
      Real.volume_Icc]
    simp
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

/-- The witness satisfies the cocycle law and joint strong continuity. -/
theorem witness_isEvolutionFamily (b : ℝ) : IsEvolutionFamily b (witness 𝕜) :=
  (witnessData 𝕜).isEvolutionFamily b

/-- The witness is contractive on the time triangle. -/
theorem witness_isContractiveOn (b : ℝ) : IsContractiveOn b (witness 𝕜) :=
  (witnessData 𝕜).isContractiveOn b

end

end EvolutionDilation
