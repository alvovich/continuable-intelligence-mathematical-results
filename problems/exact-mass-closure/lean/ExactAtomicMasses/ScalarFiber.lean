import ExactAtomicMasses.CompactFiber
import ExactAtomicMasses.MinimalFace

/-! # Closed scalar lifted fibers at a single off-point limit -/

namespace ExactAtomicMasses

open Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A scalar mass fiber is closed when closing the off-point atoms can only add the
zero-height copy of the single on-point atom. A new zero-height copy provides mass
zero at the fixed datum, and replacing it by the on-point atom controls the other end. -/
theorem closed_scalar_fiber_of_single_added_zero (A : Set (E × ℝ)) (a y : E) (w : ℝ)
    (hw : 0 ≤ w) (hoff : ∀ p ∈ A, p.2 = 0)
    (hlimit : closure A ⊆ insert (a, 0) A) :
    let C := convexHull ℝ (A ∪ {(a, w)})
    let D := convexHull ℝ (closure A ∪ {(a, w)})
    let L := Prod.fst '' C
    IsClosed L → y ∈ intrinsicInterior ℝ L →
    closure (fiber C y) = fiber D y → IsClosed (fiber C y) := by
  intro C D L hL hy hcl
  by_cases hadded : (a, (0 : ℝ)) ∈ closure A
  swap
  · have eq : closure A = A := le_antisymm
      (fun _ hp ↦ (hlimit hp).resolve_left (fun he ↦ hadded (he ▸ hp))) subset_closure
    apply closure_eq_iff_isClosed.mp
    simpa only [D, eq] using hcl
  let S := convexHull ℝ (Prod.fst '' A)
  have ha : a ∈ closure (Prod.fst '' A) :=
    image_closure_subset_closure_image continuous_fst ⟨(a, 0), hadded, rfl⟩
  have hproj : L = convexHull ℝ (Prod.fst '' A ∪ {a}) := by
    change (LinearMap.fst ℝ E ℝ) '' convexHull ℝ (A ∪ {(a, w)}) = _
    rw [LinearMap.image_convexHull]
    change convexHull ℝ (Prod.fst '' (A ∪ {(a, w)})) = _
    rw [image_union, image_singleton]
  have hSL : S ⊆ L := by
    rw [hproj]
    exact convexHull_mono subset_union_left
  have hclosure : closure S = L := by
    refine le_antisymm (closure_minimal hSL hL) ?_
    rw [hproj]
    apply convexHull_min _ (convex_convexHull ℝ _).closure
    exact union_subset (fun _ hx ↦ subset_closure (subset_convexHull ℝ _ hx))
      (singleton_subset_iff.mpr (closure_mono (subset_convexHull ℝ _) ha))
  have hne : S.Nonempty :=
    closure_nonempty_iff.mp ⟨a, closure_mono (subset_convexHull ℝ _) ha⟩
  have hsy : y ∈ S :=
    intrinsicInterior_closure_subset (convex_convexHull ℝ _) hne (hclosure ▸ hy)
  have hAimage : Prod.fst '' convexHull ℝ A = S := (LinearMap.fst ℝ E ℝ).image_convexHull A
  obtain ⟨p, hp, hp1⟩ := hAimage.symm ▸ hsy
  have hp2 : p.2 = 0 := by
    apply (convexHull_min (show A ⊆ {q | q.2 = (0 : ℝ)} from hoff) ?_) hp
    intro x hx z hz u v hu hv huv
    change u * x.2 + v * z.2 = 0
    rw [show x.2 = 0 from hx, show z.2 = 0 from hz, mul_zero, mul_zero, add_zero]
  have zeroIn : (0 : ℝ) ∈ fiber C y := by
    change (y, 0) ∈ C
    have heq : p = (y, (0 : ℝ)) := Prod.ext hp1 hp2
    rw [← heq]
    exact convexHull_mono subset_union_left hp
  let upper : Set (E × ℝ) := {p | ∃ v, (p.1, v) ∈ C ∧ p.2 ≤ v}
  have upperConvex : Convex ℝ upper := by
    intro p hp q hq u v hu hv huv
    obtain ⟨p', hp', hpp⟩ := hp
    obtain ⟨q', hq', hqq⟩ := hq
    refine ⟨u * p' + v * q', ?_, ?_⟩
    · exact convex_convexHull ℝ _ hp' hq' hu hv huv
    · exact add_le_add (mul_le_mul_of_nonneg_left hpp hu)
        (mul_le_mul_of_nonneg_left hqq hv)
  have hupper : D ⊆ upper := by
    apply convexHull_min _ upperConvex
    rintro p (hp | hp)
    · rcases hlimit hp with h0 | hA
      · subst p
        exact ⟨w, subset_convexHull ℝ _ (Or.inr rfl), hw⟩
      · exact ⟨p.2, subset_convexHull ℝ _ (Or.inl hA), le_rfl⟩
    · exact ⟨p.2, subset_convexHull ℝ _ (Or.inr hp), le_rfl⟩
  have hpos : D ⊆ {p | (0 : ℝ) ≤ p.2} := by
    apply convexHull_min
    · rintro p (hp | hp)
      · change 0 ≤ p.2
        rcases hlimit hp with h0 | hA
        · rw [h0]
        · rw [hoff p hA]
      · rcases (mem_singleton_iff.mp hp) with rfl
        exact hw
    · intro p hp q hq u v hu hv _
      exact add_nonneg (mul_nonneg hu hp) (mul_nonneg hv hq)
  apply closure_eq_iff_isClosed.mp
  apply le_antisymm _ subset_closure
  rw [hcl]
  intro z hz
  obtain ⟨z', hz', hzle⟩ := hupper (show (y, z) ∈ D from hz)
  have hz0 : 0 ≤ z := hpos (show (y, z) ∈ D from hz)
  by_cases hz'0 : z' = 0
  · have : z = 0 := le_antisymm (hzle.trans (le_of_eq hz'0)) hz0
    exact this.symm ▸ zeroIn
  let t := z / z'
  have hpos' : 0 < z' := lt_of_le_of_ne (hz0.trans hzle) (Ne.symm hz'0)
  have ht : 0 ≤ t := div_nonneg hz0 hpos'.le
  have ht1 : t ≤ 1 := (div_le_one hpos').mpr hzle
  have htz : t * z' = z := div_mul_cancel₀ _ hz'0
  have hcomb := convex_convexHull ℝ (A ∪ {(a, w)}) zeroIn hz'
    (sub_nonneg.mpr ht1) ht (by ring : 1 - t + t = 1)
  change ((1 - t) • y + t • y, (1 - t) * 0 + t * z') ∈ C at hcomb
  rw [mul_zero, zero_add, htz, ← add_smul, sub_add_cancel, one_smul] at hcomb
  exact hcomb

end ExactAtomicMasses
