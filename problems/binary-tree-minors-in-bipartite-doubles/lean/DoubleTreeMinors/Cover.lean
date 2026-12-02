import DoubleTreeMinors.Crusade

/-! # Actual cover routes in the symmetric bipartite double -/

namespace DoubleTreeMinors

open Finset Relation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The actual vertex covers of the symmetric double. -/
def doubleCovers (G : SimpleGraph V) : Set (Finset (Copy V)) :=
  {C | (double G).IsVertexCover (C : Set (Copy V))}

noncomputable def absentLeft (C : Finset (Copy V)) : Finset V :=
  univ.filter fun v => (v, false) ∉ C

noncomputable def presentRight (C : Finset (Copy V)) : Finset V :=
  univ.filter fun v => (v, true) ∈ C

@[simp] theorem mem_absentLeft (C : Finset (Copy V)) (v : V) :
    v ∈ absentLeft C ↔ (v, false) ∉ C := by simp [absentLeft]

@[simp] theorem mem_presentRight (C : Finset (Copy V)) (v : V) :
    v ∈ presentRight C ↔ (v, true) ∈ C := by simp [presentRight]

/-- Build a cover candidate from absent left vertices and retained right vertices. -/
def layerSet (S R : Finset V) : Finset (Copy V) :=
  (Sᶜ ×ˢ {false}) ∪ (R ×ˢ {true})

theorem layerSet_left (S R : Finset V) (v : V) :
    (v, false) ∈ layerSet S R ↔ v ∉ S := by simp [layerSet]

theorem layerSet_right (S R : Finset V) (v : V) :
    (v, true) ∈ layerSet S R ↔ v ∈ R := by simp [layerSet]

theorem absentLeft_layerSet (S R : Finset V) : absentLeft (layerSet S R) = S := by
  ext v
  simp [layerSet_left]

theorem presentRight_layerSet (S R : Finset V) : presentRight (layerSet S R) = R := by
  ext v
  simp [layerSet_right]

theorem layerSet_of_cover (C : Finset (Copy V)) :
    layerSet (absentLeft C) (presentRight C) = C := by
  ext ⟨v, s⟩
  cases s <;> simp [layerSet_left, layerSet_right]

theorem layerSet_card_add (S R : Finset V) :
    (layerSet S R).card + S.card = Fintype.card V + R.card := by
  rw [layerSet, card_union_of_disjoint, card_product, card_product]
  · simp only [card_singleton, mul_one]
    have h := card_compl_add_card S
    omega
  · simp [disjoint_left]

private theorem actual_cover_neighbors {G : SimpleGraph V} {C : Finset (Copy V)}
    (h : C ∈ doubleCovers G) :
    oppositeNeighbors G (absentLeft C) ⊆ presentRight C := by
  intro v hv
  obtain ⟨u, hu, e⟩ := (mem_oppositeNeighbors G _ _).mp hv
  exact (mem_presentRight C v).mpr ((h e).resolve_left ((mem_absentLeft C u).mp hu))

theorem layerSet_cover {G : SimpleGraph V} {S R : Finset V}
    (h : oppositeNeighbors G S ⊆ R) : layerSet S R ∈ doubleCovers G := by
  have edges (u v : V) (e : (double G).Adj (u, false) (v, true)) :
      (u, false) ∈ layerSet S R ∨ (v, true) ∈ layerSet S R := by
    rw [layerSet_left, layerSet_right]
    by_cases hu : u ∈ S
    · exact Or.inr (h ((mem_oppositeNeighbors G S v).mpr ⟨u, hu, e⟩))
    · exact Or.inl hu
  intro u v e
  rcases u with ⟨u, us⟩
  rcases v with ⟨v, vs⟩
  have hcross := ((double_adj G _ _).mp e).1
  cases us <;> cases vs
  · exact (hcross rfl).elim
  · exact edges u v e
  · exact (edges v u e.symm).symm
  · exact (hcross rfl).elim

private theorem layerSet_right_mono (S : Finset V) {R T : Finset V} (hst : R ⊆ T) :
    layerSet S R ⊆ layerSet S T := by
  rintro ⟨v, side⟩ hv
  cases side
  · rwa [layerSet_left, ← layerSet_left S R]
  · exact (layerSet_right S T v).mpr (hst ((layerSet_right S R v).mp hv))

omit [Fintype V] [DecidableEq V] in
private theorem cover_upward {G : SimpleGraph V} {C D : Finset (Copy V)}
    (hC : C ∈ doubleCovers G) (hsub : C ⊆ D) : D ∈ doubleCovers G := by
  intro u v edge
  exact (hC edge).imp (fun h => hsub h) (fun h => hsub h)

private theorem absentLeft_insert_left (C : Finset (Copy V)) (v : V) :
    absentLeft (insert (v, false) C) = (absentLeft C).erase v := by
  ext u
  simp [and_comm]

private theorem presentRight_insert_left (C : Finset (Copy V)) (v : V) :
    presentRight (insert (v, false) C) = presentRight C := by
  ext u
  simp

private theorem absentLeft_insert_right (C : Finset (Copy V)) (v : V) :
    absentLeft (insert (v, true) C) = absentLeft C := by
  ext u
  simp

private theorem absentLeft_side (s : Bool) :
    absentLeft (side (V := V) s) = if s then univ else ∅ := by
  cases s <;> ext v <;> simp [side]

private theorem lift_left_deletion {G : SimpleGraph V} {b : ℕ}
    {D : Finset (Copy V)} {v : V} (fresh : (v, false) ∉ D)
    (cover : D ∈ doubleCovers G) (cap : (insert (v, false) D).card ≤ Fintype.card V + b) :
    (boundary G (absentLeft D)).card + 1 ≤ b := by
  let S := absentLeft D
  let R := presentRight D
  have hN := card_le_card (actual_cover_neighbors cover)
  rw [oppositeNeighbors_card] at hN
  have hC := layerSet_card_add S R
  rw [layerSet_of_cover] at hC
  rw [card_insert_of_notMem fresh] at cap
  change S.card + (boundary G S).card ≤ R.card at hN
  change (boundary G S).card + 1 ≤ b
  omega

/-- From any actual route, retain only forward transfers from the left side. -/
theorem cover_route_crusade_with_buffer {G : SimpleGraph V} {b : ℕ}
    (h : SupportReachability.Reach (doubleCovers G) (Fintype.card V + b)
      (side false) (side true)) :
    ReflTransGen (Crusade.Step (fun S => (boundary G S).card + 1) b) ∅ univ := by
  let r := Crusade.Step (fun S => (boundary G S).card + 1) b
  have step {C D : Finset (Copy V)}
      (e : SupportReachability.BudgetStep (doubleCovers G) (Fintype.card V + b) C D)
      {T : Finset V} (hCD : absentLeft C ⊆ T) (p : ReflTransGen r ∅ T) :
      ∃ T', absentLeft D ⊆ T' ∧ ReflTransGen r ∅ T' := by
    rcases (SupportReachability.step_iff_insert C D).mp e.2.2.2.2 with
      ⟨⟨v, s⟩, fresh, hi⟩ | ⟨⟨v, s⟩, fresh, hi⟩
    · rw [cons_eq_insert] at hi
      rw [← hi]
      cases s
      · rw [absentLeft_insert_left]
        exact ⟨T, (erase_subset _ _).trans hCD, p⟩
      · rw [absentLeft_insert_right]
        exact ⟨T, hCD, p⟩
    · rw [cons_eq_insert] at hi
      rw [← hi] at hCD
      cases s
      · rw [absentLeft_insert_left] at hCD
        have bound := lift_left_deletion fresh e.2.1 (hi ▸ e.2.2.1)
        refine ⟨absentLeft D, Subset.rfl, p.tail ⟨?_, bound⟩⟩
        have hsingle : absentLeft D \ T ⊆ {v} := by
          intro u hu
          obtain ⟨hu, ht⟩ := mem_sdiff.mp hu
          by_contra hne
          exact ht (hCD (mem_erase.mpr ⟨by simpa using hne, hu⟩))
        exact (card_le_card hsingle).trans (by simp)
      · rw [absentLeft_insert_right] at hCD
        exact ⟨T, hCD, p⟩
  have pass {C : Finset (Copy V)}
      (p : ReflTransGen (SupportReachability.BudgetStep (doubleCovers G)
        (Fintype.card V + b)) (side false) C) :
      ∃ T, absentLeft C ⊆ T ∧ ReflTransGen r ∅ T := by
    induction p with
    | refl => exact ⟨∅, by simp [absentLeft_side], .refl⟩
    | tail _ e ih =>
      obtain ⟨T, hs, hp⟩ := ih
      exact step e hs hp
  obtain ⟨T, hT, p⟩ := pass h.2.2
  have eq : T = univ := eq_univ_of_forall fun v => hT (by simp [absentLeft_side])
  exact eq ▸ p

/-- Removing the one extra slot recovers precisely the usual boundary width. -/
theorem cover_route_crusade {G : SimpleGraph V} {w : ℕ}
    (h : SupportReachability.Reach (doubleCovers G) (Fintype.card V + (w + 1))
      (side false) (side true)) :
    ReflTransGen (Crusade.Step (fun S => (boundary G S).card) w) ∅ univ := by
  apply ReflTransGen.mono _ _ _ (cover_route_crusade_with_buffer h)
  intro A B step
  exact ⟨step.1, Nat.le_of_succ_le_succ step.2⟩

private theorem layerSet_left_drop {S R : Finset V} {v : V} (fresh : v ∉ S) :
    layerSet S R = insert (v, false) (layerSet (insert v S) R) := by
  ext ⟨u, s⟩
  cases s
  · simp only [layerSet_left, mem_insert, Prod.mk.injEq, and_true]
    by_cases eq : u = v
    · subst u
      simp [fresh]
    · simp [eq]
  · simp [layerSet_right]

/-- Each forward base-vertex transfer lifts to actual single-coordinate cover moves. -/
theorem transfer_route {G : SimpleGraph V} {w : ℕ} {S : Finset V} {v : V}
    (fresh : v ∉ S) (h : (boundary G (insert v S)).card ≤ w) :
    SupportReachability.Reach (doubleCovers G) (Fintype.card V + (w + 1))
      (layerSet S (oppositeNeighbors G S))
      (layerSet (insert v S) (oppositeNeighbors G (insert v S))) := by
  let T := insert v S
  let C := layerSet S (oppositeNeighbors G T)
  let D := layerSet T (oppositeNeighbors G T)
  have hT : T.card = S.card + 1 := card_insert_of_notMem fresh
  have hC := layerSet_card_add S (oppositeNeighbors G T)
  rw [oppositeNeighbors_card, hT] at hC
  have hc : C.card ≤ Fintype.card V + (w + 1) := by
    change (boundary G T).card ≤ w at h
    change C.card + S.card = _ at hC
    omega
  have hin : (v, false) ∉ D := by simp [D, T, layerSet_left]
  have source : SupportReachability.Reach (doubleCovers G) (Fintype.card V + (w + 1))
      (layerSet S (oppositeNeighbors G S)) C :=
    SupportReachability.ascending cover_upward (layerSet_cover Subset.rfl)
      (layerSet_right_mono S (oppositeNeighbors_mono G (subset_insert _ _))) hc
  have hD : D ∈ doubleCovers G := layerSet_cover Subset.rfl
  have hCD : C = insert (v, false) D := layerSet_left_drop fresh
  have hCD' : C = D.cons (v, false) hin := hCD.trans (cons_eq_insert _ _ _).symm
  have hsizeD : D.card ≤ Fintype.card V + (w + 1) := by
    rw [hCD, card_insert_of_notMem hin] at hc
    exact (Nat.le_succ _).trans hc
  exact ⟨source.1, source.2.1, source.2.2.tail ⟨
    (SupportReachability.reach_target source).1, hD, hc, hsizeD,
      (SupportReachability.step_iff_insert C D).mpr (Or.inr ⟨_, hin, hCD'.symm⟩)⟩⟩

end DoubleTreeMinors
