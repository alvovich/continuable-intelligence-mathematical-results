import DoubleTreeMinors.BinaryEdges

/-! # The edge indexing covers the entire actual complete binary tree -/

namespace DoubleTreeMinors.Binary

/-- Each undirected edge of the tree occurs in the chosen outward orientation. -/
theorem adj_iff_index (h : ℕ) (u v : Node h) :
    (tree h).Adj u v ↔ ∃ e : Edge h,
      (source h e = u ∧ target h e = v) ∨ (source h e = v ∧ target h e = u) := by
  constructor
  · induction h with
    | zero => exact fun adj => adj.elim
    | succ h ih =>
      rcases u with _ | ⟨a, u⟩ <;> rcases v with _ | ⟨b, v⟩
      · exact fun adj => ((tree (h + 1)).loopless.irrefl _ adj).elim
      · intro adj
        have eq : v = root h := (adj_root_child b v).mp adj
        subst v
        exact ⟨.inl b, Or.inl ⟨rfl, rfl⟩⟩
      · intro adj
        have eq : u = root h := (adj_root_child a u).mp adj.symm
        subst u
        exact ⟨.inl a, Or.inr ⟨rfl, rfl⟩⟩
      · intro adj
        obtain ⟨eq, inside⟩ := adj_child_child.mp adj
        subst b
        obtain ⟨e, dir | dir⟩ := ih u v inside
        · exact ⟨.inr (a, e), Or.inl ⟨congrArg (child a) dir.1, congrArg (child a) dir.2⟩⟩
        · exact ⟨.inr (a, e), Or.inr ⟨congrArg (child a) dir.1, congrArg (child a) dir.2⟩⟩
  · rintro ⟨e, ⟨he, ht⟩ | ⟨he, ht⟩⟩
    · exact ht ▸ he ▸ edge_adj h e
    · exact ht ▸ he ▸ (edge_adj h e).symm

end DoubleTreeMinors.Binary
