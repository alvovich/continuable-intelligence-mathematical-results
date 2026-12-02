import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic.Module

/-! # The minimal face of a moment hull -/

namespace ExactAtomicMasses

open Set Topology
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Points of the hull which can be extended through the datum on a segment. -/
def faceAt (K : Set E) (y : E) : Set E :=
  {x ∈ K | ∃ z ∈ K, y ∈ openSegment ℝ x z}

theorem mem_faceAt_self {K : Set E} {y : E} (hy : y ∈ K) : y ∈ faceAt K y :=
  ⟨hy, y, hy, by simp⟩

private theorem point_beyond_eq {x y z : E} {a b : ℝ} (hb : 0 < b)
    (hab : a + b = 1) (he : a • x + b • z = y) :
    y + (a / b) • (y - x) = z := by
  rw [← he]
  match_scalars <;> field_simp [hb.ne'] <;> nlinarith

private theorem openSegment_beyond (x y : E) {t : ℝ} (ht : 0 < t) :
    y ∈ openSegment ℝ x (y + t • (y - x)) := by
  rw [mem_openSegment_iff_div]
  refine ⟨t, 1, ht, zero_lt_one, ?_⟩
  match_scalars <;> field_simp [show (1 + t) ≠ 0 by positivity] <;> ring

private theorem small_beyond_mem {K : Set E} (hK : Convex ℝ K) {x y z : E}
    (hy : y ∈ K) (hz : z ∈ K) {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (he : a • x + b • z = y) (ht : 0 ≤ t) (ht' : t ≤ a / b) :
    y + t • (y - x) ∈ K := by
  let s := t / (a / b)
  have hpos : 0 < a / b := div_pos ha hb
  have hs0 : 0 ≤ s := div_nonneg ht hpos.le
  have hs1 : s ≤ 1 := (div_le_one hpos).2 ht'
  have hs : s * (a / b) = t := div_mul_cancel₀ _ hpos.ne'
  have eq : (1 - s) • y + s • z = y + t • (y - x) := by
    rw [← point_beyond_eq hb hab he]
    match_scalars <;> linarith
  rw [← eq]
  exact hK hy hz (sub_nonneg.mpr hs1) hs0 (by ring)

theorem convex_faceAt {K : Set E} {y : E} (hK : Convex ℝ K) (hy : y ∈ K) :
    Convex ℝ (faceAt K y) := by
  intro x hx w hw u v hu hv hsum
  obtain ⟨hxK, zx, hzx, ax, bx, hax, hbx, hsx, ehx⟩ := hx
  obtain ⟨hwK, zw, hzw, aw, bw, haw, hbw, hsw, ehw⟩ := hw
  let t := min (ax / bx) (aw / bw)
  have ht : 0 < t := lt_min (div_pos hax hbx) (div_pos haw hbw)
  have sx := small_beyond_mem hK hy hzx hax hbx hsx ehx ht.le
    (min_le_left (ax / bx) (aw / bw))
  have sw := small_beyond_mem hK hy hzw haw hbw hsw ehw ht.le
    (min_le_right (ax / bx) (aw / bw))
  refine ⟨hK hxK hwK hu hv hsum, y + t • (y - (u • x + v • w)), ?_,
    openSegment_beyond _ _ ht⟩
  have eq : u • (y + t • (y - x)) + v • (y + t • (y - w)) =
      y + t • (y - (u • x + v • w)) := by
    match_scalars <;> nlinarith
  rw [← eq]
  exact hK sx sw hu hv hsum

theorem faceAt_isExtreme {K : Set E} {y : E} (hK : Convex ℝ K) :
    IsExtreme ℝ K (faceAt K y) := by
  refine ⟨fun _ h => h.1, ?_⟩
  intro x hx w hw q hq hsegment
  obtain ⟨_, z, hz, c, d, hc, hd, hcd, hqeq⟩ := hq
  obtain ⟨a,b,ha,hb,hab,e⟩ := hsegment
  let u := c*b+d
  have hu : 0 < u := by positivity
  let z' := (c*b/u) • w + (d/u) • z
  have hsum : c*b/u + d/u = 1 := by
    rw [← add_div, div_self hu.ne']
  have hz' : z' ∈ K :=
    hK hw hz (div_nonneg (mul_nonneg hc.le hb.le) hu.le) (div_nonneg hd.le hu.le) hsum
  have htotal : c*a+u = 1 := by
    dsimp [u]
    linear_combination c * hab + hcd
  refine ⟨hx, z', hz', c*a, u, mul_pos hc ha, hu, htotal, ?_⟩
  rw [← hqeq, ← e]
  dsimp [z']
  match_scalars <;> field_simp [show c*b+d ≠ 0 from hu.ne']

/-- Every face containing the datum contains the constructed face. -/
theorem faceAt_minimal {K L : Set E} {y : E} (hL : IsExtreme ℝ K L) (hy : y ∈ L) :
    faceAt K y ⊆ L := by
  rintro x ⟨hx, z, hz, h⟩
  exact hL.left_mem_of_mem_openSegment hx hz hy h


private theorem intrinsicInterior_openSegment {S : Set E} (hS : Convex ℝ S)
    {x z y : E} (hx : x ∈ intrinsicInterior ℝ S) (hz : z ∈ S)
    (hy : y ∈ openSegment ℝ x z) : y ∈ intrinsicInterior ℝ S := by
  obtain ⟨x', hx', rfl⟩ := mem_intrinsicInterior.mp hx
  have : Nonempty (affineSpan ℝ S) := ⟨x'⟩
  let z' : affineSpan ℝ S := ⟨z, mem_affineSpan ℝ hz⟩
  let e := AffineIsometryEquiv.constVSub ℝ x'
  let g := (affineSpan ℝ S).subtype.comp e.symm.toAffineEquiv.toAffineMap
  let T := g ⁻¹' S
  have hT : Convex ℝ T := hS.affine_preimage g
  have hxT : e x' ∈ interior T := by
    change e x' ∈ interior (e.symm.toHomeomorph ⁻¹' ((↑) ⁻¹' S))
    rw [← e.symm.toHomeomorph.preimage_interior]
    simpa only [mem_preimage, AffineIsometryEquiv.coe_toHomeomorph,
      AffineIsometryEquiv.symm_apply_apply] using hx'
  have hzT : e z' ∈ T := by
    change ((e.symm (e z') : affineSpan ℝ S) : E) ∈ S
    simpa only [AffineIsometryEquiv.symm_apply_apply] using hz
  rw [openSegment_eq_image_lineMap] at hy
  obtain ⟨t, ht, hty⟩ := hy
  let u := AffineMap.lineMap (e x') (e z') t
  have hu : u ∈ interior T := by
    change AffineMap.lineMap (e x') (e z') t ∈ interior T
    rw [AffineMap.lineMap_apply_module]
    exact hT.combo_interior_self_mem_interior hxT hzT (sub_pos.mpr ht.2) ht.1.le (by ring)
  have hug : g u = y := by
    change g (AffineMap.lineMap (e x') (e z') t) = y
    rw [g.apply_lineMap]
    have gx : g (e x') = (x' : E) := congrArg Subtype.val (e.symm_apply_apply x')
    have gz : g (e z') = z := congrArg Subtype.val (e.symm_apply_apply z')
    rwa [gx, gz]
  refine mem_intrinsicInterior.mpr ⟨e.symm u, ?_, hug⟩
  change u ∈ e.symm.toHomeomorph ⁻¹' interior ((↑) ⁻¹' S)
  rw [e.symm.toHomeomorph.preimage_interior]
  exact hu

theorem mem_intrinsicInterior_faceAt [FiniteDimensional ℝ E]
    {K : Set E} {y : E} (hK : Convex ℝ K) (hy : y ∈ K) :
    y ∈ intrinsicInterior ℝ (faceAt K y) := by
  have hL := convex_faceAt hK hy
  obtain ⟨x, hx⟩ := (show (faceAt K y).Nonempty from ⟨y, mem_faceAt_self hy⟩).intrinsicInterior hL
  obtain ⟨hxK, z, hzK, hyxz⟩ := intrinsicInterior_subset hx
  have hzL : z ∈ faceAt K y := ⟨hzK, x, hxK, by rwa [openSegment_symm]⟩
  exact intrinsicInterior_openSegment hL hx hzL hyxz


theorem isClosed_faceAt [FiniteDimensional ℝ E] {K : Set E} {y : E}
    (hK : Convex ℝ K) (hclosed : IsClosed K) (hy : y ∈ K) :
    IsClosed (faceAt K y) := by
  let L := faceAt K y
  have hLsubset : L ⊆ K := (faceAt_isExtreme hK).subset
  apply closure_eq_iff_isClosed.mp
  apply Subset.antisymm _ subset_closure
  intro z hz
  have hzK : z ∈ K := closure_minimal hLsubset hclosed hz
  let span := affineSpan ℝ L
  have hzS : z ∈ span :=
    closure_minimal (subset_affineSpan ℝ L) span.closed_of_finiteDimensional hz
  obtain ⟨u, hu, huy⟩ := mem_intrinsicInterior.mp (mem_intrinsicInterior_faceAt hK hy)
  have hU : ((↑) ⁻¹' L : Set span) ∈ 𝓝 u := mem_interior_iff_mem_nhds.mp hu
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let t := r / (‖y - z‖ + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have hyS : y ∈ span := huy ▸ u.property
  have hdir : y - z ∈ span.direction := AffineSubspace.vsub_mem_direction hyS hzS
  have hvS : y + t • (y - z) ∈ span := by
    simpa only [vadd_eq_add, add_comm] using
      AffineSubspace.vadd_mem_of_mem_direction (span.direction.smul_mem t hdir) hyS
  let v : span := ⟨y + t • (y - z), hvS⟩
  have hv : v ∈ Metric.ball u r := by
    change dist (y + t • (y - z)) (u : E) < r
    rw [huy, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    dsimp [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  have hvL : (v : E) ∈ L := hball hv
  exact ⟨hzK, v, hLsubset hvL, openSegment_beyond z y ht⟩


/-- In finite dimension the relative interior of the closure of a convex set
already belongs to that convex set. -/
theorem intrinsicInterior_closure_subset [FiniteDimensional ℝ E] {S : Set E}
    (hS : Convex ℝ S) (hne : S.Nonempty) :
    intrinsicInterior ℝ (closure S) ⊆ S := by
  intro y hy
  let A := affineSpan ℝ S
  have hspan : affineSpan ℝ (closure S) = A := by
    apply le_antisymm
    · exact affineSpan_le.mpr
        (closure_minimal (subset_affineSpan ℝ S) A.closed_of_finiteDimensional)
    · exact affineSpan_mono ℝ subset_closure
  obtain ⟨x, hx⟩ := hne.intrinsicInterior hS
  obtain ⟨x', hx', _⟩ := mem_intrinsicInterior.mp hx
  have : Nonempty A := ⟨x'⟩
  let e := AffineIsometryEquiv.constVSub ℝ x'
  let g := A.subtype.comp e.symm.toAffineEquiv.toAffineMap
  let T := g ⁻¹' S
  have hT : Convex ℝ T := hS.affine_preimage g
  have hEmb : IsEmbedding g := IsEmbedding.subtypeVal.comp e.symm.isometry.isEmbedding
  have himage : g '' T = S := by
    apply image_preimage_eq_of_subset
    intro z hz
    let z' : A := ⟨z, subset_affineSpan ℝ S hz⟩
    exact ⟨e z', congrArg Subtype.val (e.symm_apply_apply z')⟩
  have hcl : closure T = g ⁻¹' closure S := by
    rw [hEmb.closure_eq_preimage_closure_image, himage]
  have hInt : (interior T).Nonempty := by
    use e x'
    change e x' ∈ interior (e.symm.toHomeomorph ⁻¹' ((↑) ⁻¹' S))
    rw [← e.symm.toHomeomorph.preimage_interior]
    simpa only [mem_preimage, AffineIsometryEquiv.coe_toHomeomorph,
      AffineIsometryEquiv.symm_apply_apply] using hx'
  unfold intrinsicInterior at hy
  rw [hspan] at hy
  obtain ⟨y', hy', rfl⟩ := hy
  have hyT : e y' ∈ interior (closure T) := by
    rw [hcl]
    change e y' ∈ interior (e.symm.toHomeomorph ⁻¹' ((↑) ⁻¹' closure S))
    rw [← e.symm.toHomeomorph.preimage_interior]
    simpa only [mem_preimage, AffineIsometryEquiv.coe_toHomeomorph,
      AffineIsometryEquiv.symm_apply_apply] using hy'
  rw [hT.interior_closure_eq_interior_of_nonempty_interior hInt] at hyT
  have hyS := interior_subset hyT
  change ((e.symm (e y') : A) : E) ∈ S at hyS
  rwa [AffineIsometryEquiv.symm_apply_apply] at hyS

end ExactAtomicMasses
