import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Projection

/-! # Integrals of finite-dimensional convex-valued maps -/

open Set MeasureTheory
open Filter

namespace ExactAtomicMasses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem supportingFunctional {C : Set E} (hC : Convex ℝ C) (hn : C.Nonempty)
    {y : E} (hy : y ∈ closure C) (hyC : y ∉ C) :
    ∃ l : E →L[ℝ] ℝ, (∀ z ∈ C, l z ≤ l y) ∧ ∃ z ∈ C, l z < l y := by
  let S := affineSpan ℝ C
  have hyS : y ∈ S :=
    closure_minimal (subset_affineSpan ℝ C) S.closed_of_finiteDimensional hy
  let y' : S := ⟨y, hyS⟩
  let := (⟨y'⟩ : Nonempty S)
  let t : S.direction ≃ᵃⁱ[ℝ] S := AffineIsometryEquiv.vaddConst ℝ y'
  let A : Set S.direction := t ⁻¹' ((↑) ⁻¹' C : Set S)
  let := hn.coe_sort
  have hA : Convex ℝ A := hC.affine_preimage (S.subtype.comp t.toAffineEquiv.toAffineMap)
  have hS : affineSpan ℝ ((↑) ⁻¹' C : Set S) = ⊤ := affineSpan_coe_preimage_eq_top C
  have hspan : affineSpan ℝ A = ⊤ := by
    change affineSpan ℝ (t.toAffineEquiv ⁻¹' ((↑) ⁻¹' C : Set S)) = ⊤
    rw [← AffineSubspace.comap_span t.toAffineEquiv, hS, AffineSubspace.comap_top]
  have hzero : (0 : S.direction) ∉ interior A := by
    intro h
    apply hyC
    have hz := interior_subset h
    change ((t (0 : S.direction) : S) : E) ∈ C at hz
    simpa [t, AffineIsometryEquiv.coe_vaddConst, y'] using hz
  obtain ⟨f, hf, hbound⟩ := geometric_hahn_banach_of_nonempty_interior_point hA hzero
    (hA.interior_nonempty_iff_affineSpan_eq_top.mpr hspan)
  have hstrict : ∃ v ∈ A, f v < 0 := by
    by_contra! h
    let K := AffineSubspace.mk' (0 : S.direction) f.toLinearMap.ker
    have hKA : affineSpan ℝ A ≤ K := affineSpan_le.mpr fun x hx => by
      change x -ᵥ (0 : S.direction) ∈ f.toLinearMap.ker
      have hb := hbound x hx
      rw [map_zero] at hb
      simpa using le_antisymm hb (h x hx)
    rw [hspan, top_le_iff] at hKA
    apply hf
    ext x
    have hx : x ∈ K := hKA ▸ AffineSubspace.mem_top ℝ S.direction x
    change x -ᵥ (0 : S.direction) ∈ f.toLinearMap.ker at hx
    simpa using hx
  obtain ⟨sub, hsub⟩ := S.direction.exists_isCompl
  let proj := (S.direction.projectionOnto sub hsub).toContinuousLinearMap
  let l := f.comp proj
  have eval (v : S.direction) : l (t v : E) = f v + l y := by
    have hv : (t v : E) = (v : E) + y := rfl
    rw [hv, map_add]
    change f (proj (v : E)) + l y = _
    rw [show proj (v : E) = v from Submodule.projectionOnto_apply_left hsub v]
  refine ⟨l, ?_, ?_⟩
  · intro z hz
    let z' : S := ⟨z, subset_affineSpan ℝ C hz⟩
    let v := t.symm z'
    have hv : t v = z' := t.apply_symm_apply z'
    have hvA : v ∈ A := by
      change ((t v : S) : E) ∈ C
      rw [hv]
      exact hz
    have h := hbound v hvA
    rw [map_zero] at h
    have e := eval v
    rw [hv] at e
    change l z = _ at e
    linarith
  · obtain ⟨v, hv, hlt⟩ := hstrict
    refine ⟨(t v : E), hv, ?_⟩
    rw [eval]
    linarith

private theorem shrink_convex_support {C : Set E} {y : E} {l : E →L[ℝ] ℝ}
    (hinside : (C ∩ {z | l z = l y}).Nonempty) (houtside : ∃ z ∈ C, l z < l y) :
    Module.finrank ℝ (affineSpan ℝ (C ∩ {z | l z = l y})).direction <
      Module.finrank ℝ (affineSpan ℝ C).direction := by
  let B := C ∩ {z | l z = l y}
  let A := AffineSubspace.mk' y l.toLinearMap.ker
  have hBA : affineSpan ℝ B ≤ A := affineSpan_le.mpr fun x hx => by
    change x -ᵥ y ∈ l.toLinearMap.ker
    have he : l x = l y := hx.2
    simpa only [vsub_eq_sub, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
      sub_eq_zero] using he
  have hlt : affineSpan ℝ B < affineSpan ℝ C := by
    refine lt_of_le_of_ne (affineSpan_mono ℝ inter_subset_left) ?_
    intro h
    obtain ⟨z, hz, hlt⟩ := houtside
    have hzA : z ∈ A := hBA (h.symm ▸ subset_affineSpan ℝ C hz)
    change z -ᵥ y ∈ l.toLinearMap.ker at hzA
    exact hlt.ne (by simpa only [vsub_eq_sub, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero] using hzA)
  exact Submodule.finrank_lt_finrank_of_lt
    (AffineSubspace.direction_lt_of_nonempty hlt (hinside.affineSpan ℝ))

/-- An integrable probability barycenter lies in the finite-dimensional convex set carrying
the integrand, even when that set is not closed. -/
theorem integral_mem_convex_of_ae {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {f : X → E} (hf : Integrable f ν)
    {C : Set E} (hC : Convex ℝ C) (hfC : ∀ᵐ x ∂ν, f x ∈ C) :
    (∫ x, f x ∂ν) ∈ C := by
  let y := ∫ x, f x ∂ν
  by_contra h
  have hclosed : y ∈ closure C :=
    hC.closure.integral_mem isClosed_closure (hfC.mono fun _ hx => subset_closure hx) hf
  have hn : C.Nonempty := by
    obtain ⟨x, hx⟩ := hfC.exists
    exact ⟨f x, hx⟩
  obtain ⟨l, hl, hstrict⟩ := supportingFunctional hC hn hclosed h
  let g : X → ℝ := fun x => l y - l (f x)
  have hg : Integrable g ν := (integrable_const (l y)).sub (l.integrable_comp hf)
  have hg0 : 0 ≤ᵐ[ν] g := hfC.mono fun x hx => sub_nonneg.mpr (hl (f x) hx)
  have hgi : (∫ x, g x ∂ν) = 0 := by
    change (∫ x, l y - l (f x) ∂ν) = 0
    rw [integral_sub (integrable_const _) (l.integrable_comp hf), l.integral_comp_comm hf,
      integral_const, probReal_univ, one_smul, sub_self]
  have hz := (integral_eq_zero_iff_of_nonneg_ae hg0 hg).mp hgi
  let B := C ∩ {z | l z = l y}
  have hfB : ∀ᵐ x ∂ν, f x ∈ B := by
    filter_upwards [hfC, hz] with x hx he
    exact ⟨hx, (sub_eq_zero.mp he).symm⟩
  have hB : B.Nonempty := by
    obtain ⟨x, hx⟩ := hfB.exists
    exact ⟨f x, hx⟩
  have hdec := shrink_convex_support hB hstrict
  have hconvB : Convex ℝ B := hC.inter ((convex_singleton (l y)).linear_preimage l.toLinearMap)
  exact h (integral_mem_convex_of_ae hf hconvB hfB).1
termination_by Module.finrank ℝ (affineSpan ℝ C).direction
decreasing_by exact hdec

end ExactAtomicMasses
