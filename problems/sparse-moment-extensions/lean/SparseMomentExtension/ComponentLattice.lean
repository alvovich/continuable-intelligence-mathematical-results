import SparseMomentExtension.IntegerTriangular
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Pi

/-!
# The integer quotient of an edge-difference lattice
-/

open Set

namespace SparseMomentExtension

section

variable {κ γ : Type*} [Fintype κ]

/-- Sum the integer coordinates over each fiber of the given projection. -/
noncomputable def componentSum (part : κ → γ) : (κ → ℤ) →ₗ[ℤ] (γ → ℤ) := by
  classical
  exact {
    toFun x j := ∑ i, if part i = j then x i else 0
    map_add' := by
      intro x y
      ext j
      change (∑ i, if part i = j then x i + y i else 0) =
        (∑ i, if part i = j then x i else 0) + ∑ i, if part i = j then y i else 0
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      split <;> simp_all
    map_smul' := by
      intro c x
      ext j
      change (∑ i, if part i = j then c * x i else 0) = c * ∑ i, if part i = j then x i else 0
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      split <;> simp_all }

omit [Fintype κ] in
/-- The integer vector (e_u-e_v). -/
noncomputable def coordinateEdge (u v : κ) : κ → ℤ := by
  classical
  exact Pi.single u 1 - Pi.single v 1

theorem componentSum_edge_zero (part : κ → γ) (u v : κ) (h : part u = part v) :
    componentSum part (coordinateEdge u v) = 0 := by
  classical
  have hs (i : κ) : componentSum part (Pi.single i (1 : ℤ)) = Pi.single (part i) 1 := by
    ext j
    change (∑ k, if part k = j then Pi.single i (1 : ℤ) k else 0) = (Pi.single (part i) 1 : γ → ℤ) j
    rw [Finset.sum_eq_single i]
    · by_cases hi : part i = j
      · subst j
        simp
      · simp [hi, Ne.symm hi]
    · intro k _ hk
      simp [hk]
    · simp
  rw [coordinateEdge, map_sub, hs, hs, h, sub_self]

/-- A section of the projection specifies a linear section of its coordinate-sum map. -/
noncomputable def liftComponents (part : κ → γ) (repr : γ → κ) :
    (γ → ℤ) →ₗ[ℤ] (κ → ℤ) := by
  classical
  exact {
    toFun y i := if i = repr (part i) then y (part i) else 0
    map_add' := by
      intro y z
      ext i
      change (if i = repr (part i) then y (part i) + z (part i) else 0) =
        (if i = repr (part i) then y (part i) else 0) +
          (if i = repr (part i) then z (part i) else 0)
      by_cases hi : i = repr (part i)
      · simp only [if_pos hi]
      · simp only [if_neg hi, zero_add]
    map_smul' := by
      intro c y
      ext i
      change (if i = repr (part i) then c * y (part i) else 0) =
        c * (if i = repr (part i) then y (part i) else 0)
      by_cases hi : i = repr (part i)
      · simp only [if_pos hi]
      · simp only [if_neg hi, mul_zero] }

theorem componentSum_liftComponents (part : κ → γ) (repr : γ → κ)
    (hsection : Function.RightInverse repr part) :
    Function.RightInverse (liftComponents part repr) (componentSum part) := by
  classical
  intro y
  ext j
  change (∑ i, if part i = j then
    if i = repr (part i) then y (part i) else 0 else 0) = y j
  rw [Finset.sum_eq_single (repr j)]
  · simp [hsection j]
  · intro i _ hi
    by_cases hp : part i = j <;> simp [hp, hi]
  · simp

/-- Every vector summing to zero on each component is an integer combination of
within-component coordinate differences. The decomposition uses one representative per fiber. -/
theorem kernel_componentSum_mem_span (part : κ → γ) (repr : γ → κ)
    (hsection : Function.RightInverse repr part) {x : κ → ℤ}
    (hx : x ∈ (componentSum part).ker) :
    x ∈ Submodule.span ℤ {d | ∃ u v, part u = part v ∧ d = coordinateEdge u v} := by
  classical
  have hs (j : γ) : (∑ i, if part i = j then x i else 0) = 0 :=
    congrFun ((LinearMap.mem_ker).mp hx) j
  have hrep_eq (i j : γ) : repr i = repr j ↔ i = j :=
    hsection.injective.eq_iff
  have hcancel : (∑ i, Pi.single (repr (part i)) (x i) : κ → ℤ) = 0 := by
    ext k
    simp only [Finset.sum_apply, Pi.zero_apply]
    by_cases hk : ∃ j, repr j = k
    · obtain ⟨j, rfl⟩ := hk
      rw [← hs j]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : part i = j
      · simp [h]
      · simp [h, Ne.symm h, hrep_eq]
    · push Not at hk
      exact Finset.sum_eq_zero fun i _ => by simp [Ne.symm (hk (part i))]
  have hdecomp : (∑ i, (x i) • coordinateEdge i (repr (part i))) = x := by
    simp_rw [coordinateEdge, smul_sub, ← Pi.single_smul', smul_eq_mul, mul_one]
    rw [Finset.sum_sub_distrib, Finset.univ_sum_single, hcancel, sub_zero]
  rw [← hdecomp]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, repr (part i), (hsection (part i)).symm, rfl⟩)

/-- The same statement with the edge generators of a graph. Coordinate differences within
one connected component are obtained by telescoping along a walk. -/
theorem edgeLattice_eq_componentSum_kernel (G : SimpleGraph κ) :
    Submodule.span ℤ {d | ∃ u v, G.Adj u v ∧ d = coordinateEdge u v} =
      (componentSum G.connectedComponentMk).ker := by
  classical
  let D : Submodule ℤ (κ → ℤ) := Submodule.span ℤ
    {d | ∃ u v, G.Adj u v ∧ d = coordinateEdge u v}
  change D = _
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨u, v, huv, rfl⟩
    exact LinearMap.mem_ker.mpr (componentSum_edge_zero _ _ _
      (SimpleGraph.ConnectedComponent.sound huv.reachable))
  · intro x hx
    have hsurj : Function.Surjective G.connectedComponentMk := fun c =>
      c.ind fun v => ⟨v, rfl⟩
    obtain ⟨repr, hrepr⟩ := hsurj.hasRightInverse
    have hwithin := kernel_componentSum_mem_span G.connectedComponentMk repr hrepr hx
    refine (Submodule.span_le.mpr ?_ : (Submodule.span ℤ
      {d | ∃ u v, G.connectedComponentMk u = G.connectedComponentMk v ∧
        d = coordinateEdge u v}) ≤ D) hwithin
    rintro _ ⟨u, v, huv, rfl⟩
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact huv
    clear huv
    induction w with
    | nil => simp [coordinateEdge]
    | @cons a b c hab _ ih =>
      have hstep : coordinateEdge a b ∈ D := Submodule.subset_span ⟨a, b, hab, rfl⟩
      have habc : coordinateEdge a b + coordinateEdge b c = coordinateEdge a c := by
        unfold coordinateEdge
        abel
      exact habc ▸ D.add_mem hstep ih

end

end SparseMomentExtension
