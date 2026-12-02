import TwoMoveBipartite.Threshold

namespace TwoMoveBipartite

open scoped symmDiff

variable {L : Type*} [Fintype L]

/-- The star whose center is absent from the leaf set. -/
def star (L : Type*) : SimpleGraph (Option L) where
  Adj u v := (u = none ∧ v ≠ none) ∨ (v = none ∧ u ≠ none)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2 h.1) (fun h => h.2 h.1)⟩

def leaves (L : Type*) [Fintype L] : Finset (Option L) :=
  Finset.univ.map ⟨some, Option.some_injective L⟩

@[simp] theorem mem_leaves {v : Option L} : v ∈ leaves L ↔ v ≠ none := by
  cases v <;> simp [leaves]

theorem leaves_independent : Independent (star L) (leaves L) := by
  intro u v hu hv h
  exact h.elim (fun h => mem_leaves.mp hu h.1) (fun h => mem_leaves.mp hv h.1)

theorem leaf_support_card {X : Finset (Option L)} (hX : X ⊆ leaves L)
    (h : Connected (star L) X) : X.card = 1 := by
  classical
  obtain ⟨a, ha, hr⟩ := h
  have hsingle : X = {a} := by
    ext b
    rw [Finset.mem_singleton]
    constructor
    · intro hb
      exact (hr b hb).stays (P := fun v => v = a) rfl
        (fun _ _ hu hv he _ => (leaves_independent (hX hu) (hX hv) he).elim)
    · rintro rfl
      exact ha
  simp [hsingle]

/-- A star has a two-move route through its center. Holding the center
outside every state rules out two moves for at least three leaves. -/
theorem star_separation [DecidableEq L] (hL : 3 ≤ Fintype.card L) :
    WithinTwo (Independent (star L)) (star L) (leaves L) ∅ ∧
      ¬WithinTwo (fun S => S ⊆ leaves L) (star L) (leaves L) ∅ := by
  have hcard : (leaves L).card = Fintype.card L := by simp [leaves]
  have hcenter : Connected (star L) ({none} : Finset (Option L)) := by
    refine ⟨none, by simp, fun b hb => ?_⟩
    have h : b = none := by simpa using hb
    subst b
    exact Within.refl (by simp)
  have hEmptyLeft (S : Finset (Option L)) : ∅ ∆ S = S := by
    ext v
    simp [Finset.mem_symmDiff]
  have hEmptyRight (S : Finset (Option L)) : S ∆ ∅ = S :=
    (symmDiff_comm _ _).trans (hEmptyLeft S)
  constructor
  · refine Or.inr (Or.inr ⟨{none}, ?_, ?_, ?_⟩)
    · intro a b ha hb h
      have ha' : a = none := Finset.mem_singleton.mp ha
      have hb' : b = none := Finset.mem_singleton.mp hb
      exact (star L).loopless.irrefl _ (hb' ▸ ha' ▸ h)
    · have hAll : leaves L ∆ {none} = leaves L ∪ {none} := by
        ext v
        cases v <;> simp [Finset.mem_symmDiff]
      rw [Move, hAll]
      refine ⟨none, by simp, fun b hb => ?_⟩
      by_cases h : b = none
      · subst b
        exact Within.refl hb
      · exact Within.edge (by simp) hb (Or.inl ⟨rfl, h⟩)
    · simpa only [Move, hEmptyLeft] using hcenter
  · rintro (he | hm | ⟨Z, hZ, hm, hn⟩)
    · rw [he, Finset.card_empty] at hcard
      omega
    · have hc : Connected (star L) (leaves L) := by
        simpa only [Move, hEmptyRight] using hm
      have h := leaf_support_card Finset.Subset.rfl hc
      omega
    · have hc : Connected (star L) (leaves L \ Z) := by
        simpa only [Move, diff_of_subset hZ] using hm.symm
      have hd : Connected (star L) Z := by simpa only [Move, hEmptyLeft] using hn
      have h₁ := leaf_support_card Finset.sdiff_subset hc
      have h₂ := leaf_support_card hZ hd
      have hs := Finset.card_sdiff_add_card_eq_card hZ
      omega

end TwoMoveBipartite
