/-
The witness for the negative answer to Problem 7.4 of arXiv:2501.16314v4: a contractive evolution
family on `L²(ℝ)`, sot-continuous on the whole of `Δ`, whose adjoint family is not norm continuous
at a named vector, and which therefore has no unitary dilation.
-/
import UnitaryDilation.Counterexample.IncomingFamily
import UnitaryDilation.Counterexample.Projection

open MeasureTheory Filter Topology
open scoped ENNReal

namespace UnitaryDilation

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

/-- The named vector: the indicator of `[0, 1]` translated by `log b`,
`y ↦ 1_{[0, 1]} (log b + y)`. -/
def witnessVector (b : ℝ) : L2R 𝕜 := transL 𝕜 (Real.log b) (bump 𝕜)

theorem witnessVector_eq (b : ℝ) :
    witnessVector 𝕜 b = (witnessData 𝕜).U (Real.log b) ((witnessData 𝕜).Q (bump 𝕜)) := by
  change transL 𝕜 (Real.log b) (bump 𝕜) = transL 𝕜 (Real.log b) (QL 𝕜 (bump 𝕜))
  rw [QL_bump]

/-- The witness is an evolution family on `Δ`, sot-continuous on the whole of `Δ`. -/
theorem witness_isEvolutionFamily (b : ℝ) : IsEvolutionFamily b (witness 𝕜) :=
  (witnessData 𝕜).isEvolutionFamily b

/-- The witness is contractive. -/
theorem witness_isContractiveOn (b : ℝ) : IsContractiveOn b (witness 𝕜) :=
  (witnessData 𝕜).isContractiveOn b

/-- The adjoint family `s ↦ T (b, s)† v` is not norm continuous on `[0, b]` at the named
vector `v`. -/
theorem witness_adjoint_not_continuousOn {b : ℝ} (hb : 0 < b) :
    ¬ ContinuousOn (fun s => (witness 𝕜 b s).adjoint (witnessVector 𝕜 b)) (Set.Icc 0 b) := by
  rw [witnessVector_eq]
  refine (witnessData 𝕜).adjoint_not_continuousOn hb (bump 𝕜) ?_
  change QL 𝕜 (bump 𝕜) ≠ 0
  rw [QL_bump]
  exact bump_ne_zero 𝕜

/-- **The witness.** A contractive evolution family, sot-continuous on the whole of `Δ`, whose
adjoint family is not norm continuous at the named vector. -/
theorem witness_spec {b : ℝ} (hb : 0 < b) :
    IsEvolutionFamily b (witness 𝕜) ∧ IsContractiveOn b (witness 𝕜) ∧
      ¬ ContinuousOn (fun s => (witness 𝕜 b s).adjoint (witnessVector 𝕜 b)) (Set.Icc 0 b) :=
  ⟨witness_isEvolutionFamily 𝕜 b, witness_isContractiveOn 𝕜 b,
    witness_adjoint_not_continuousOn 𝕜 hb⟩

/-- **The corollary.** The witness has no unitary dilation, on a Hilbert space of any universe. -/
theorem witness_not_hasUnitaryDilation {b : ℝ} (hb : 0 < b) :
    ¬ HasUnitaryDilation.{u} b (witness 𝕜) := by
  intro h
  exact witness_adjoint_not_continuousOn 𝕜 hb
    (adjoint_continuousOn_of_hasUnitaryDilation h b hb (le_refl b) _)

/-- The negative answer in the quantifier prefix of Problem 7.4: for every `b > 0` there is a
Hilbert space carrying a contractive evolution family on `Δ` with no unitary dilation. -/
theorem exists_contractive_evolutionFamily_without_unitaryDilation {b : ℝ} (hb : 0 < b) :
    ∃ T : ℝ → ℝ → L2R 𝕜 →L[𝕜] L2R 𝕜,
      IsEvolutionFamily b T ∧ IsContractiveOn b T ∧ ¬ HasUnitaryDilation.{u} b T :=
  ⟨witness 𝕜, witness_isEvolutionFamily 𝕜 b, witness_isContractiveOn 𝕜 b,
    witness_not_hasUnitaryDilation 𝕜 hb⟩

end

end UnitaryDilation
