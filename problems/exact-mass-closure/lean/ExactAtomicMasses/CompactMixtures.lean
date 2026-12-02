import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-! # Compact physical decision sets admit attained finite randomized decisions -/

namespace ExactAtomicMasses.CompactMixtures
noncomputable section
open scoped BigOperators

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- A finite mixture can be padded to a fixed carrier without changing its barycenter. -/
theorem pad_mixture {J : Type*} [Fintype J] {N : ℕ} (e : J ↪ Fin N)
    (w : J → ℝ) (z : J → V) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (s : Set V) (hz : ∀ i, z i ∈ s) (z₀ : V) (hz₀ : z₀ ∈ s) :
    ∃ a ∈ stdSimplex ℝ (Fin N), ∃ q : Fin N → V,
      (∀ j, q j ∈ s) ∧ ∑ j, a j • q j = ∑ i, w i • z i := by
  classical
  let a := fun j => ∑ i, if e i = j then w i else 0
  let q := Function.extend e z (fun _ => z₀)
  have hq (i : J) : q (e i) = z i := e.injective.extend_apply z (fun _ => z₀) i
  refine ⟨a, ⟨?_, ?_⟩, q, ?_, ?_⟩
  · intro j
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp_all
  · dsimp only [a]
    rw [Finset.sum_comm]
    simpa using hw1
  · intro j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h
      rw [hq]
      exact hz i
    · rw [show q j = z₀ from Function.extend_apply' z (fun _ => z₀) j h]
      exact hz₀
  · simp only [a, Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hq]

/-- Caratheodory gives a common dimension-controlled finite carrier for every barycenter. -/
theorem hull_fixed_mixture (s : Set V) (hs : s.Nonempty) {x : V}
    (hx : x ∈ convexHull ℝ s) :
    ∃ a ∈ stdSimplex ℝ (Fin (Module.finrank ℝ V + 1)),
    ∃ q : Fin (Module.finrank ℝ V + 1) → V,
      (∀ j, q j ∈ s) ∧ ∑ j, a j • q j = x := by
  classical
  obtain ⟨J, inst, z, w, hz, hind, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
  let := inst
  have hcard : Fintype.card J ≤ Module.finrank ℝ V + 1 :=
    hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  let e : J ↪ Fin (Module.finrank ℝ V + 1) :=
    (Fintype.equivFin J).toEmbedding.trans (Fin.castLEEmb hcard)
  obtain ⟨z₀, hz₀⟩ := hs
  obtain ⟨a, ha, q, hq, he⟩ := pad_mixture e w z (fun i => (hw i).le) hw1 s
    (fun i => hz (Set.mem_range_self i)) z₀ hz₀
  exact ⟨a, ha, q, hq, he.trans hsum⟩

/-- In finite dimension, the convex hull of an arbitrary compact set is compact. -/
theorem compact_convexHull (s : Set V) (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  by_cases hne : s.Nonempty
  · let N := Module.finrank ℝ V + 1
    let D := (stdSimplex ℝ (Fin N)) ×ˢ Set.pi Set.univ (fun _ : Fin N => s)
    let f := fun z : (Fin N → ℝ) × (Fin N → V) => ∑ i, z.1 i • z.2 i
    have hc : IsCompact D := (isCompact_stdSimplex ℝ (Fin N)).prod
      (isCompact_univ_pi fun _ => hs)
    have hf : Continuous f := by fun_prop
    have he : convexHull ℝ s = f '' D := by
      ext x
      constructor
      · intro hx
        obtain ⟨a, ha, q, hq, hsum⟩ := hull_fixed_mixture s hne hx
        exact ⟨(a, q), ⟨ha, fun i _ => hq i⟩, hsum⟩
      · rintro ⟨⟨a, q⟩, ⟨ha, hq⟩, rfl⟩
        exact mem_convexHull_of_exists_fintype a q ha.1 ha.2
          (fun i => hq i (Set.mem_univ i)) rfl
    rw [he]
    exact hc.image hf
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

end
end ExactAtomicMasses.CompactMixtures
