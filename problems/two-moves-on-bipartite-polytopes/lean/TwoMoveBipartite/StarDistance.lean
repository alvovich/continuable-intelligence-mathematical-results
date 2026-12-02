import TwoMoveBipartite.Example

namespace TwoMoveBipartite

open scoped symmDiff

variable {V : Type*} [DecidableEq V]

/-- A route of `k` moves from `P` to `Q` whose intermediate and final states are valid. -/
inductive Route (valid : Finset V → Prop) (G : SimpleGraph V) : Finset V → Finset V → ℕ → Prop
  | refl (P : Finset V) : Route valid G P P 0
  | step {P Z Q : Finset V} {k : ℕ} : valid Z → Move G P Z → Route valid G Z Q k →
      Route valid G P Q (k + 1)

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- With the center held absent, every move between leaf sets changes just one leaf. -/
theorem restricted_move_card {S T : Finset (Option L)} (hS : S ⊆ leaves L)
    (hT : T ⊆ leaves L) (h : Move (star L) S T) : (S ∆ T).card = 1 :=
  leaf_support_card (fun v hv => by
    rcases Finset.mem_symmDiff.mp hv with ⟨hv, _⟩ | ⟨hv, _⟩
    · exact hS hv
    · exact hT hv) h

/-- A restricted route changes at most one leaf per move. -/
theorem restricted_route_card {S U : Finset (Option L)} {k : ℕ} (hS : S ⊆ leaves L)
    (h : Route (fun Z => Z ⊆ leaves L) (star L) S U k) : (S ∆ U).card ≤ k := by
  induction h with
  | refl P => simp
  | @step P Z Q k hZ hm _ ih =>
    have h₁ := restricted_move_card hS hZ hm
    have h₂ := ih hZ
    have htri : P ∆ Q ⊆ P ∆ Z ∪ Z ∆ Q := symmDiff_triangle P Z Q
    have := (Finset.card_le_card htri).trans (Finset.card_union_le _ _)
    omega

/-- Removing the leaves one at a time gives a restricted route of length `|S|` to the empty
set. -/
theorem restricted_route_to_empty {S : Finset (Option L)} (hS : S ⊆ leaves L) :
    Route (fun Z => Z ⊆ leaves L) (star L) S ∅ S.card := by
  induction S using Finset.induction_on with
  | empty => exact Route.refl ∅
  | @insert a S ha ih =>
    have hS' : S ⊆ leaves L := (Finset.subset_insert a S).trans hS
    rw [Finset.card_insert_of_notMem ha]
    refine Route.step hS' ?_ (ih hS')
    have hd : insert a S ∆ S = {a} := by
      ext v
      by_cases hv : v = a
      · subst v; simp [Finset.mem_symmDiff, ha]
      · simp [Finset.mem_symmDiff, hv]
    rw [Move, hd]
    refine ⟨a, by simp, fun b hb => ?_⟩
    have h : b = a := by simpa using hb
    subst b
    exact Within.refl (by simp)

/-- With the center held absent, the distance from all leaves to the empty set is the number
`t` of leaves. -/
theorem restricted_distance :
    IsLeast {k | Route (fun Z => Z ⊆ leaves L) (star L) (leaves L) ∅ k} (Fintype.card L) := by
  have hcard : (leaves L).card = Fintype.card L := by simp [leaves]
  refine ⟨hcard ▸ restricted_route_to_empty Finset.Subset.rfl, fun k hk => ?_⟩
  have h := restricted_route_card Finset.Subset.rfl hk
  have he : leaves L ∆ (∅ : Finset (Option L)) = leaves L := by
    ext v
    simp [Finset.mem_symmDiff]
  rw [he, hcard] at h
  exact h

/-- On a star with `t ≥ 3` leaves, the route through the center has length two, no route of
length at most two avoids the center, and with the center held absent the distance is `t`. -/
theorem star_temporary_vertex (hL : 3 ≤ Fintype.card L) :
    WithinTwo (Independent (star L)) (star L) (leaves L) ∅ ∧
      ¬WithinTwo (fun S => S ⊆ leaves L) (star L) (leaves L) ∅ ∧
      IsLeast {k | Route (fun Z => Z ⊆ leaves L) (star L) (leaves L) ∅ k} (Fintype.card L) :=
  ⟨(star_separation hL).1, (star_separation hL).2, restricted_distance⟩

end TwoMoveBipartite
