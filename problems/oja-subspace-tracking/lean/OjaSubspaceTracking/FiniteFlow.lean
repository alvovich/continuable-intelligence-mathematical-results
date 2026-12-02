import OjaSubspaceTracking.RadialClip
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Order.IntermediateValue

namespace OjaSubspaceTracking

open Set Metric
open scoped NNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Picard iteration gives a full derivative throughout the selected compact observation
interval, using two margins in the integration interval. -/
theorem exists_finite_clipped_flow {F : ℝ → E → E} {a b R : ℝ} (hab : a ≤ b)
    (hR : 0 ≤ R) (x₀ : E) (L K : ℝ≥0)
    (hcont : ∀ x, ContinuousOn (F · x) (Icc (a - 1) (b + 1)))
    (hbound : ∀ t ∈ Icc (a - 1) (b + 1), ∀ x, ‖x‖ ≤ R → ‖F t x‖ ≤ L)
    (hLip : ∀ t ∈ Icc (a - 1) (b + 1), LipschitzOnWith K (F t) (closedBall 0 R)) :
    ∃ X : ℝ → E, X a = x₀ ∧
      ∀ t ∈ Icc a b, HasDerivAt X (F t (radialClip R (X t))) t := by
  let F' : ℝ → E → E := fun t x ↦ F t (radialClip R x)
  have hT : 0 ≤ max (b + 1 - a) (a - (a - 1)) :=
    (by linarith : 0 ≤ a - (a - 1)).trans (le_max_right _ _)
  let T : ℝ≥0 := ⟨max (b + 1 - a) (a - (a - 1)), hT⟩
  have hInit : a ∈ Icc (a - 1) (b + 1) := ⟨by linarith, by linarith⟩
  have hPIC : IsPicardLindelof F' ⟨a, hInit⟩ x₀ (L * T) 0 L (K * 2) := by
    constructor
    · intro t ht
      have hClip : MapsTo (radialClip (E := E) R) univ (closedBall 0 R) := by
        intro x _
        rw [mem_closedBall, dist_zero_right]
        exact norm_radialClip_le hR x
      exact ((hLip t ht).comp (radialClip_lipschitz hR).lipschitzOnWith hClip).mono (subset_univ _)
    · intro x _
      exact hcont (radialClip R x)
    · intro t ht x _
      exact hbound t ht _ (norm_radialClip_le hR x)
    · change (L : ℝ) * (T : ℝ) ≤ ((L * T : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ)
      rw [NNReal.coe_mul, NNReal.coe_zero, sub_zero]
  obtain ⟨X, hX, hDeriv⟩ := hPIC.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨X, hX, fun t ht ↦ ?_⟩
  have hmem : Icc (a - 1) (b + 1) ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  exact (hDeriv t (mem_of_mem_nhds hmem)).hasDerivAt hmem

omit [CompleteSpace E] in
/-- A strictly larger clipping radius never becomes active when the original flow's
a priori estimate keeps every solution inside a smaller ball. -/
theorem unclip_flow {F : ℝ → E → E} {a b R S : ℝ} (hRS : R < S)
    {X : ℝ → E} (hX₀ : ‖X a‖ ≤ R)
    (hX : ∀ t ∈ Icc a b, HasDerivAt X (F t (radialClip S (X t))) t)
    (hstay : ∀ t ∈ Icc a b, (∀ u ∈ Icc a t, HasDerivAt X (F u (X u)) u) → ‖X t‖ ≤ R) :
    ∀ t ∈ Icc a b, HasDerivAt X (F t (X t)) t ∧ ‖X t‖ ≤ R := by
  have hS : ∀ t ∈ Icc a b, ‖X t‖ < S := by
    intro t ht
    by_contra! htS
    let H := Icc a t ∩ (fun u ↦ ‖X u‖) ⁻¹' {S}
    have hCont : ContinuousOn (fun u ↦ ‖X u‖) (Icc a t) := by
      intro u hu
      exact (hX u ⟨hu.1, hu.2.trans ht.2⟩).continuousAt.norm.continuousWithinAt
    have hHclosed : IsClosed H :=
      hCont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hHc : IsCompact H := isCompact_Icc.of_isClosed_subset hHclosed inter_subset_left
    obtain ⟨v, hv, hvS⟩ := (intermediate_value_Icc ht.1 hCont) ⟨hX₀.trans hRS.le, htS⟩
    have hHne : H.Nonempty := ⟨v, hv, hvS⟩
    obtain ⟨c, hc, hmin⟩ := hHc.exists_isMinOn hHne continuous_id.continuousOn
    have hcS : ‖X c‖ = S := hc.2
    have hclip (u : ℝ) (hu : u ∈ Icc a c) : ‖X u‖ ≤ S := by
      by_contra! huS
      have hut : Icc a u ⊆ Icc a t := Icc_subset_Icc_right (hu.2.trans hc.1.2)
      obtain ⟨w, hw, hwS⟩ := (intermediate_value_Icc hu.1 (hCont.mono hut))
        ⟨hX₀.trans hRS.le, huS.le⟩
      have hwH : w ∈ H := ⟨hut hw, hwS⟩
      have hcw : c ≤ w := hmin hwH
      have hcu : c = u := le_antisymm (hcw.trans hw.2) hu.2
      rw [← hcu, hcS] at huS
      exact (lt_irrefl _ huS)
    have hder (u : ℝ) (hu : u ∈ Icc a c) : HasDerivAt X (F u (X u)) u := by
      have hd := hX u ⟨hu.1, hu.2.trans (hc.1.2.trans ht.2)⟩
      rwa [radialClip_eq_self (hclip u hu)] at hd
    have h := hstay c ⟨hc.1.1, hc.1.2.trans ht.2⟩ hder
    exact (not_le_of_gt hRS) (hcS ▸ h)
  have hder (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt X (F t (X t)) t := by
    have h := hX t ht
    rwa [radialClip_eq_self (hS t ht).le] at h
  exact fun t ht ↦ ⟨hder t ht, hstay t ht fun u hu ↦ hder u ⟨hu.1, hu.2.trans ht.2⟩⟩

end

end OjaSubspaceTracking
