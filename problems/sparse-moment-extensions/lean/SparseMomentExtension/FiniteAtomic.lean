import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Finite positive atomic representation for a joint integrable family
-/

open MeasureTheory Set Filter Module
open scoped Topology

namespace SparseMomentExtension

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

private theorem conic_integral_mem_of_full_almost_everywhere_span (s : Set E)
    (f : α → E) (μ : Measure α) (hf : Integrable f μ)
    (hae : ∀ᵐ x ∂μ, f x ∈ s)
    (hspan : Submodule.span ℝ s = ⊤)
    (hsep : ∀ g : E →L[ℝ] ℝ, (∀ᵐ x ∂μ, g (f x) = 0) → g = 0) :
    (∫ x, f x ∂μ) ∈ PointedCone.hull ℝ s := by
  let C := PointedCone.hull ℝ s
  let K : Set E := C
  let z := ∫ x, f x ∂μ
  change z ∈ K
  have hconvex : Convex ℝ K := C.convex
  have hzC : (0 : E) ∈ K := C.zero_mem
  have hspanK : Submodule.span ℝ K = ⊤ :=
    top_unique (hspan ▸ Submodule.span_mono PointedCone.subset_hull)
  have haffine : affineSpan ℝ K = ⊤ := by
    have hgiven : Submodule.span ℝ (Set.range (Subtype.val : K → E)) = ⊤ := by
      rwa [Subtype.range_coe]
    have hg := affineSpan_singleton_union_vadd_eq_top_of_span_eq_top (0 : E) hgiven
    rw [show ({(0 : E)} ∪ (fun v : E ↦ v +ᵥ (0 : E)) '' K) = K by
      simp only [vadd_eq_add, add_zero, image_id']
      exact Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr hzC)] at hg
    exact hg
  have hinside : (interior K).Nonempty :=
    hconvex.interior_nonempty_iff_affineSpan_eq_top.mpr haffine
  by_contra hz
  have hout : z ∉ interior K := fun h ↦ hz (interior_subset h)
  obtain ⟨g, hg⟩ := geometric_hahn_banach_point_open hconvex.interior isOpen_interior hout
  have hgnonzero : g ≠ 0 := by
    obtain ⟨p, hp⟩ := hinside
    intro h0
    simpa [h0] using hg p hp
  have hbound (y : E) (hy : y ∈ K) : g z ≤ g y := by
    have hcl : y ∈ closure (interior K) := by
      rw [hconvex.closure_interior_eq_closure_of_nonempty_interior hinside]
      exact subset_closure hy
    exact closure_minimal (fun p hp ↦ (hg p hp).le)
      (isClosed_le continuous_const g.continuous) hcl
  have hG0 : g z ≤ 0 := by simpa using hbound 0 hzC
  have hnonneg (y : E) (hy : y ∈ K) : 0 ≤ g y := by
    by_contra! hnegative
    let k : ℝ := (g z - 1) / g y
    have hk : 0 ≤ k := div_nonneg_of_nonpos (by linarith) hnegative.le
    have hp := hbound (k • y) (C.smul_mem hk hy)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (ne_of_lt hnegative)] at hp
    linarith
  have han : 0 ≤ᵐ[μ] (fun x ↦ g (f x)) := hae.mono fun x hx ↦
    hnonneg (f x) (PointedCone.subset_hull hx)
  have hi : (∫ x, g (f x) ∂μ) = g z := g.integral_comp_comm hf
  have hint := (integral_nonneg_of_ae han).trans_eq hi
  have hzero : (∫ x, g (f x) ∂μ) = 0 := hi.trans (le_antisymm hG0 hint)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae han (g.integrable_comp hf)).mp hzero
  exact hgnonzero (hsep g hae0)

/-- The integral of an arbitrary integrable finite-dimensional family belongs to the
positive finite conic hull of its actual range. No assumption is made on the total
mass of the measure and the conic hull need not be closed. -/
theorem integral_mem_finite_positive_conic_hull
    (f : α → E) (μ : Measure α) (hf : Integrable f μ) :
    (∫ x, f x ∂μ) ∈ PointedCone.hull ℝ (Set.range f) := by
  classical
  let P (n : ℕ) : Prop := ∃ V : Submodule ℝ E, finrank ℝ V = n ∧ ∀ᵐ x ∂μ, f x ∈ V
  have hex : ∃ n, P n := ⟨finrank ℝ (⊤ : Submodule ℝ E), ⊤, rfl,
    Filter.Eventually.of_forall (fun _ ↦ Submodule.mem_top)⟩
  obtain ⟨V, hVdim, hv⟩ := Nat.find_spec hex
  have hmin (W : Submodule ℝ E) (hw : ∀ᵐ x ∂μ, f x ∈ W) :
      finrank ℝ V ≤ finrank ℝ W := hVdim.trans_le (Nat.find_min' hex ⟨W, rfl, hw⟩)
  obtain ⟨U, hUV⟩ := V.exists_isCompl
  let pi : E →L[ℝ] V := (V.projectionOnto U hUV).toContinuousLinearMap
  let g : α → V := pi ∘ f
  let s : Set V := {v | v.val ∈ Set.range f}
  have hpi : ∀ᵐ x ∂μ, (g x : E) = f x := hv.mono fun x hx ↦
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hUV ⟨f x, hx⟩)
  have hgs : ∀ᵐ x ∂μ, g x ∈ s := hpi.mono fun x h ↦ ⟨x, h.symm⟩
  have hg : Integrable g μ := pi.integrable_comp hf
  have hfull (W : Submodule ℝ V) (hw : ∀ᵐ x ∂μ, g x ∈ W) : W = ⊤ := by
    let W' := W.map V.subtype
    have hw' : ∀ᵐ x ∂μ, f x ∈ W' := by
      filter_upwards [hw, hpi] with x hx hp
      exact ⟨g x, hx, hp⟩
    have hdim : finrank ℝ V ≤ finrank ℝ W :=
      (hmin W' hw').trans_eq (Submodule.finrank_map_subtype_eq V W)
    exact Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le W).antisymm hdim)
  have hspan : Submodule.span ℝ s = ⊤ :=
    hfull _ (hgs.mono fun _ h ↦ Submodule.subset_span h)
  have hsep (L : V →L[ℝ] ℝ) (hL : ∀ᵐ x ∂μ, L (g x) = 0) : L = 0 := by
    have hker : L.ker = ⊤ := hfull _ hL
    have he := LinearMap.ker_eq_top.mp hker
    ext v
    exact LinearMap.congr_fun he v
  have hi := conic_integral_mem_of_full_almost_everywhere_span s g μ hg hgs hspan hsep
  have hh : PointedCone.hull ℝ s ≤ (PointedCone.hull ℝ (Set.range f)).comap V.subtype := by
    apply Submodule.span_le.mpr
    exact fun _ hx ↦ PointedCone.subset_hull hx
  have hvg : V.subtype (∫ x, g x ∂μ) ∈ PointedCone.hull ℝ (Set.range f) := hh hi
  rw [show V.subtype (∫ x, g x ∂μ) = ∫ x, f x ∂μ from
    (V.subtypeL.integral_comp_comm hg).symm.trans (integral_congr_ae hpi)] at hvg
  exact hvg

end SparseMomentExtension
