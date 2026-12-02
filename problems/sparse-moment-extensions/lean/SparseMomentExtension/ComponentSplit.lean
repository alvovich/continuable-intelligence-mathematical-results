import SparseMomentExtension.ComponentLattice

/-!
# Combining the graph quotient and the unit triangular lattice
-/

open LinearMap

namespace SparseMomentExtension

private theorem comap_range_of_comp_eq {U V W : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [Module ℤ U] [Module ℤ V] [Module ℤ W]
    (q : V →ₗ[ℤ] W) (B : U →ₗ[ℤ] V) :
    (q.comp B).range.comap q = q.ker ⊔ B.range := by
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu⟩ : ∃ u, q (B u) = q x := hx
    have hxK : x - B u ∈ q.ker := mem_ker.mpr (by rw [map_sub, hu, sub_self])
    have hxB : B u ∈ B.range := ⟨u, rfl⟩
    simpa only [sub_add_cancel] using Submodule.add_mem_sup hxK hxB
  · intro hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    obtain ⟨u, hu⟩ := hb
    have h0 : q a = 0 := mem_ker.mp ha
    change q x ∈ (q.comp B).range
    exact ⟨u, by simp only [comp_apply, ← hab, hu, map_add, h0, zero_add]⟩

private theorem isCompl_comap_and_map_section {V W : Type*}
    [AddCommGroup V] [AddCommGroup W] [Module ℤ V] [Module ℤ W]
    (q : V →ₗ[ℤ] W) (e : W →ₗ[ℤ] V) (hright : Function.RightInverse e q)
    (S T : Submodule ℤ W) (hcompl : IsCompl S T) :
    IsCompl (S.comap q) (T.map e) := by
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
  · intro x hx hxT
    obtain ⟨z, hz, rfl⟩ := hxT
    have hzS : z ∈ S := by
      change q (e z) ∈ S at hx
      simpa only [hright z] using hx
    rw [Submodule.disjoint_def.mp hcompl.disjoint z hzS hz, map_zero]
  · refine Submodule.eq_top_iff'.mpr fun x => ?_
    have hx : q x ∈ S ⊔ T := hcompl.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨y, hy, z, hz, h⟩ := Submodule.mem_sup.mp hx
    have hcomap : x - e z ∈ S.comap q := by
      change q (x - e z) ∈ S
      rw [map_sub, hright z, ← h, add_sub_cancel_right]
      exact hy
    have hmap : e z ∈ T.map e := ⟨z, hz, rfl⟩
    simpa only [sub_add_cancel] using Submodule.add_mem_sup hcomap hmap

/-- The lattice from graph edge differences and finitely many more rows splits when the
projected rows have unit triangular coordinates. This is the integral splitting mechanism
for lexicographic faces. -/
theorem edgeAndRowLattice_isCompl_of_unitTriangular
    {κ ι : Type*} [Fintype κ] [Fintype ι] [LinearOrder ι]
    (G : SimpleGraph κ) (row : ι → κ → ℤ) (pivot : ι → G.ConnectedComponent)
    (hdiag : ∀ i, componentSum G.connectedComponentMk (row i) (pivot i) = 1)
    (htri : ∀ i j, j < i → componentSum G.connectedComponentMk (row i) (pivot j) = 0) :
    ∃ Q : Submodule ℤ (κ → ℤ),
      IsCompl (Submodule.span ℤ {v | ∃ u w, G.Adj u w ∧ v = coordinateEdge u w} ⊔
        (rowSynthesis row).range) Q := by
  classical
  let q := componentSum G.connectedComponentMk
  have hsurj : Function.Surjective G.connectedComponentMk := fun c =>
    c.ind fun v => ⟨v, rfl⟩
  obtain ⟨rep, hrep⟩ := hsurj.hasRightInverse
  let e := liftComponents G.connectedComponentMk rep
  have he : Function.RightInverse e q := componentSum_liftComponents _ _ hrep
  obtain ⟨_, _, T, hT⟩ := rowSynthesis_split_of_unitTriangular (fun i ↦ q (row i)) pivot hdiag htri
  have hproj : rowSynthesis (fun i ↦ q (row i)) = q.comp (rowSynthesis row) := by
    ext x j
    simp only [rowSynthesis_eq_sum, comp_apply, map_sum, map_smul]
  rw [hproj] at hT
  have hp := isCompl_comap_and_map_section q e he _ T hT
  rw [comap_range_of_comp_eq, ← edgeLattice_eq_componentSum_kernel G] at hp
  exact ⟨_, hp⟩

end SparseMomentExtension
