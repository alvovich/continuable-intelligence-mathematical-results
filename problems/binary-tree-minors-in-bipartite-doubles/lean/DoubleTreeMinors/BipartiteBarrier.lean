import DoubleTreeMinors.SupportBarriers

/-! # Exact barrier between two alternative complete retained supports -/

namespace BipartiteBarrier
open SupportReachability SupportBarriers
variable {E : Type*} [DecidableEq E]

/-- The actual complete-bipartite requirements permit precisely the two complete support choices. -/
def sufficientFamily (L R : Finset E) : Set (Finset E) := {S | L ⊆ S ∨ R ⊆ S}

omit [DecidableEq E] in
/-- This family is upward closed under retained-coordinate acquisition. -/
theorem family_upward (L R : Finset E) {A B : Finset E}
    (hA : A ∈ sufficientFamily L R) (hAB : A ⊆ B) : B ∈ sufficientFamily L R :=
  hA.elim (fun h => Or.inl (h.trans hAB)) (fun h => Or.inr (h.trans hAB))

omit [DecidableEq E] in
/-- Every pair is hit iff one side is entirely retained: the source sufficiency class. -/
theorem hitting_iff (L R S : Finset E) :
    (∀ l ∈ L, ∀ r ∈ R, l ∈ S ∨ r ∈ S) ↔ S ∈ sufficientFamily L R := by
  classical
  constructor
  · intro h
    by_cases hL : L ⊆ S
    · exact Or.inl hL
    · obtain ⟨l, hl, hls⟩ := Finset.not_subset.mp hL
      exact Or.inr (fun r hr => (h l hl r hr).resolve_left hls)
  · rintro (hL | hR) l hl r hr
    · exact Or.inl (hL hl)
    · exact Or.inr (hR hr)

/-- Any admissible coordinate route must at some point fund the whole union. -/
theorem route_requires_union (L R : Finset E) (k : ℕ)
    (h : Reach (sufficientFamily L R) k L R) : (L ∪ R).card ≤ k := by
  by_contra hn
  have hk : k < (L ∪ R).card := Nat.lt_of_not_ge hn
  have invariant : ∀ S, Relation.ReflTransGen (BudgetStep (sufficientFamily L R) k) L S →
      L ⊆ S := by
    intro S p
    induction p with
    | refl => exact le_rfl
    | @tail A B p step ih =>
      rcases step.2.1 with hL | hR
      · exact hL
      · rcases step.2.2.2.2 with hAB | hBA
        · exact ih.trans hAB.le
        · have hu : L ∪ R ⊆ A := Finset.union_subset ih (hR.trans hBA.le)
          have hc := (Finset.card_le_card hu).trans step.2.2.1
          omega
  have hLR := invariant R h.2.2
  have he : L ∪ R = R := Finset.union_eq_right.mpr hLR
  have hr := (reach_target h).2
  rw [he] at hk
  omega

/-- The generalized two-support barrier is the full union, even for unequal or overlapping sides. -/
theorem exact_union_barrier (L R : Finset E) :
    barrier (sufficientFamily L R) (family_upward L R)
      ⟨L, Or.inl le_rfl⟩ ⟨R, Or.inr le_rfl⟩ = (L ∪ R).card :=
  le_antisymm (barrier_upper _ _ _ _)
    (route_requires_union L R _ (barrier_attained _ _ _ _))

/-- The equal-size disjoint bipartite sides give the exact attained value 2n. -/
theorem disjoint_equal_sides_barrier (L R : Finset E) (n : ℕ)
    (disjoint : Disjoint L R) (hL : L.card = n) (hR : R.card = n) :
    barrier (sufficientFamily L R) (family_upward L R)
      ⟨L, Or.inl le_rfl⟩ ⟨R, Or.inr le_rfl⟩ = 2 * n := by
  rw [exact_union_barrier, Finset.card_union_of_disjoint disjoint, hL, hR]
  omega

end BipartiteBarrier
