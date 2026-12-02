import WignerDilation.OperatorProofs.SupportCone
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Sequences

/-! # Support convergence on a common compact carrier -/

open Filter Metric Set TopologicalSpace
open scoped Topology

namespace WignerDilation.OperatorProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real directional support value of a nonempty compact set. -/
noncomputable def levelSupport (K : NonemptyCompacts E) (f : E →L[ℝ] ℝ) : ℝ :=
  sSup (f '' (K : Set E))

theorem exists_max_levelSupport (K : NonemptyCompacts E) (f : E →L[ℝ] ℝ) :
    ∃ x ∈ (K : Set E), f x = levelSupport K f := by
  obtain ⟨x, hx, max⟩ := K.isCompact.exists_isMaxOn K.nonempty f.continuous.continuousOn
  have hmax : IsGreatest (f '' (K : Set E)) (f x) := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact max hy
  exact ⟨x, hx, hmax.csSup_eq.symm⟩

theorem apply_le_levelSupport {K : NonemptyCompacts E} {x : E}
    (hx : x ∈ (K : Set E)) (f : E →L[ℝ] ℝ) : f x ≤ levelSupport K f := by
  exact le_csSup (K.isCompact.image f.continuous).bddAbove ⟨x, hx, rfl⟩

theorem levelSupport_le {K : NonemptyCompacts E} {f : E →L[ℝ] ℝ} {r : ℝ}
    (h : ∀ x ∈ (K : Set E), f x ≤ r) : levelSupport K f ≤ r := by
  obtain ⟨x, hx, he⟩ := exists_max_levelSupport K f
  exact he ▸ h x hx

omit [NormedSpace ℝ E] in
private theorem nearest_of_mem (K L : NonemptyCompacts E) {x : E} (hx : x ∈ (K : Set E)) :
    ∃ y ∈ (L : Set E), dist x y ≤ dist K L := by
  obtain ⟨y, hy, eq⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
  exact ⟨y, hy, eq ▸ infDist_le_hausdorffDist_of_mem hx (edist_ne_top K L)⟩

private theorem support_le_transport (K L : NonemptyCompacts E) (f : E →L[ℝ] ℝ) :
    levelSupport K f ≤ levelSupport L f + ‖f‖ * dist K L := by
  obtain ⟨x, hx, eq⟩ := exists_max_levelSupport K f
  obtain ⟨y, hy, near⟩ := nearest_of_mem K L hx
  have hf := (Real.le_norm_self (f (x - y))).trans (f.le_opNorm (x - y))
  rw [map_sub, ← dist_eq_norm] at hf
  have hb := mul_le_mul_of_nonneg_left near (norm_nonneg f)
  have hmax := apply_le_levelSupport hy f
  linarith

/-- Support changes by at most the operator norm times the Hausdorff distance. -/
theorem levelSupport_continuous (f : E →L[ℝ] ℝ) :
    Continuous fun K : NonemptyCompacts E => levelSupport K f := by
  apply LipschitzWith.continuous (K := ‖f‖₊)
  apply LipschitzWith.of_dist_le_mul
  intro K L
  rw [Real.dist_eq]
  change |levelSupport K f - levelSupport L f| ≤ ‖f‖ * dist K L
  exact abs_sub_le_iff.mpr
    ⟨by linarith [support_le_transport K L f],
      by
        have h := support_le_transport L K f
        rw [dist_comm L K] at h
        linarith⟩

omit [NormedSpace ℝ E] in
private theorem closest_points_converge {α : Type*} {l : Filter α}
    {L : NonemptyCompacts E} {K : α → NonemptyCompacts E} (h : Tendsto K l (𝓝 L))
    {x : E} (hx : x ∈ (L : Set E)) :
    ∃ y : α → E, (∀ n, y n ∈ (K n : Set E)) ∧ Tendsto y l (𝓝 x) := by
  choose y hy hdist using fun n => nearest_of_mem L (K n) hx
  refine ⟨y, hy, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := (Metric.tendsto_nhds.mp h) ε hε
  exact ht.mono fun n hn => calc
    dist (y n) x = dist x (y n) := dist_comm _ _
    _ ≤ dist L (K n) := hdist n
    _ < ε := by rwa [dist_comm]

private theorem convex_of_hausdorff_limit {α : Type*} {l : Filter α} [l.NeBot]
    {L : NonemptyCompacts E} {K : α → NonemptyCompacts E}
    (conv : ∀ n, Convex ℝ (K n : Set E)) (h : Tendsto K l (𝓝 L)) :
    Convex ℝ (L : Set E) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨xk, hxk, htx⟩ := closest_points_converge h hx
  obtain ⟨yk, hyk, hty⟩ := closest_points_converge h hy
  let z n := a • xk n + b • yk n
  have hz : Tendsto z l (𝓝 (a • x + b • y)) := (htx.const_smul _).add (hty.const_smul _)
  have hpair := hz.prodMk_nhds h
  have himage := lipschitz_infDist.continuous.continuousAt.tendsto.comp hpair
  have hz0 : Tendsto (fun n => infDist (z n) (K n : Set E)) l (𝓝 0) := by
    have he (n : α) : infDist (z n) (K n : Set E) = 0 :=
      infDist_zero_of_mem (conv n (hxk n) (hyk n) ha hb hab)
    simp only [he, tendsto_const_nhds]
  have zero := tendsto_nhds_unique himage hz0
  exact (L.isCompact.isClosed.mem_iff_infDist_zero L.nonempty).mpr zero

private theorem support_ext {K L : NonemptyCompacts E}
    (kC : Convex ℝ (K : Set E)) (lC : Convex ℝ (L : Set E))
    (same : ∀ f : E →L[ℝ] ℝ, levelSupport K f = levelSupport L f) : K = L := by
  have sub (A B : NonemptyCompacts E) (bC : Convex ℝ (B : Set E))
      (hh : ∀ f : E →L[ℝ] ℝ, levelSupport A f ≤ levelSupport B f) :
      (A : Set E) ⊆ (B : Set E) := by
    intro x hx
    by_contra no
    obtain ⟨f, r, all, hx'⟩ := geometric_hahn_banach_closed_point bC B.isCompact.isClosed no
    have hr := levelSupport_le (fun y hy => (all y hy).le)
    exact (hx'.trans_le ((apply_le_levelSupport hx f).trans ((hh f).trans hr))).false
  exact NonemptyCompacts.ext (subset_antisymm
    (sub K L lC fun f => (same f).le) (sub L K kC fun f => (same f).ge))

omit [NormedSpace ℝ E] in
private theorem isCompact_nonemptyCompacts_subsets {B : Set E} (hB : IsCompact B) :
    IsCompact {K : NonemptyCompacts E | (K : Set E) ⊆ B} := by
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  have rangeVal : range (Subtype.val : B → E) = B := Subtype.range_coe
  rw [← rangeVal, ← NonemptyCompacts.range_map Topology.IsInducing.subtypeVal]
  exact isCompact_range continuous_subtype_val.nonemptyCompacts_map

/-- Directional support convergence under a common compact bound gives convergence in the
Hausdorff metric. The pointwise convergence need not be uniform in the direction. -/
theorem tendsto_of_levelSupport {K : ℕ → NonemptyCompacts E} {L : NonemptyCompacts E}
    {B : Set E} (hB : IsCompact B) (cap : ∀ n, (K n : Set E) ⊆ B)
    (kC : ∀ n, Convex ℝ (K n : Set E)) (lC : Convex ℝ (L : Set E))
    (limits : ∀ f : E →L[ℝ] ℝ, Tendsto (fun n => levelSupport (K n) f) atTop
      (𝓝 (levelSupport L f))) : Tendsto K atTop (𝓝 L) := by
  by_contra fail
  have fail' := mt Metric.tendsto_nhds.mpr fail
  push Not at fail'
  obtain ⟨ε, hε, hbad⟩ := fail'
  have often : ∃ᶠ n in atTop, ε ≤ dist (K n) L := by
    simpa only [not_lt, not_not] using Filter.not_eventually.mp hbad
  let C := {Z : NonemptyCompacts E | (Z : Set E) ⊆ B} ∩ {Z | ε ≤ dist Z L}
  have compactC : IsCompact C := (isCompact_nonemptyCompacts_subsets hB).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have use : ∃ᶠ n in atTop, K n ∈ C := often.mono fun n hn => ⟨cap n, hn⟩
  obtain ⟨P, hP, φ, hφ, ht⟩ := compactC.tendsto_subseq' use
  have equal (f : E →L[ℝ] ℝ) : levelSupport P f = levelSupport L f :=
    tendsto_nhds_unique ((levelSupport_continuous f).continuousAt.tendsto.comp ht)
      ((limits f).comp hφ.tendsto_atTop)
  have eq := support_ext (convex_of_hausdorff_limit (fun n => kC (φ n)) ht) lC equal
  have out : ε ≤ dist P L := hP.2
  rw [eq, dist_self] at out
  exact hε.not_ge out

end WignerDilation.OperatorProofs
