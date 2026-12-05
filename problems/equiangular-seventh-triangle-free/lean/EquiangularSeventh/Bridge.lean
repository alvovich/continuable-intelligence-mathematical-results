import EquiangularSeventh.Statement
import EquiangularSeventh.Rung

/-!
# Bridges between the statement and the proof modules

The proof modules work with their own forms of the notions of `Statement`: a code as a structure
(`GramBridge.IsCode`), the Gram form through `GramBridge.W`, its own copy of the graph of negative
pairs (`GramBridge.negGraph`) and triangle-freeness as `KClass.TriFree`. Each is equivalent to the
form used in `Statement`.
-/

namespace EquiangularSeventh

open scoped InnerProductSpace

variable {n d : ℕ}

/-- The two forms of a `{±1/7}`-code agree. -/
theorem isCode_iff (v : Fin n → EuclideanSpace ℝ (Fin d)) : IsCode v ↔ GramBridge.IsCode v :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.unit, h.ang⟩⟩

/-- The two graphs of negative pairs are equal. -/
theorem negGraph_eq (v : Fin n → EuclideanSpace ℝ (Fin d)) : negGraph v = GramBridge.negGraph v :=
  rfl

/-- The two forms of a Perron switching agree: `‖∑ z_i v_i‖² = ⟪W v z, W v z⟫`. -/
theorem perronCode_iff (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    PerronCode v ↔ GramBridge.PerronCode v := by
  simp only [PerronCode, GramBridge.PerronCode, GramBridge.W, real_inner_self_eq_norm_sq]

/-- A graph has no triangle in the sense of `KClass.TriFree` iff it has no `3`-clique. -/
theorem triFree_iff_cliqueFree {V : Type*} (G : SimpleGraph V) :
    KClass.TriFree G ↔ G.CliqueFree 3 := by
  classical
  constructor
  · intro h t ht
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 ht
    exact h a b c hab hbc hac.symm
  · intro h a b c hab hbc hca
    exact h {a, b, c} (SimpleGraph.is3Clique_triple_iff.2 ⟨hab, hca.symm, hbc⟩)

/-- Every code of at least one vector has a Perron switching (the form of `Statement`). -/
theorem exists_perron_switching (v : Fin n → EuclideanSpace ℝ (Fin d)) (hn : 0 < n) :
    ∃ σ : Fin n → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ PerronCode (fun i => σ i • v i) := by
  obtain ⟨σ, hs, hP⟩ := GramBridge.perron_switch v ⟨0, hn⟩
  exact ⟨σ, hs, (perronCode_iff _).2 hP⟩

end EquiangularSeventh
