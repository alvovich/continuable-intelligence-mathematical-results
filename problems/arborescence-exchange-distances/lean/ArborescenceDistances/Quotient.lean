import ArborescenceDistances.Distance
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Set

/-!
# Endpoint-refined counts and exact path lifting

An arc class may depend on local endpoints and membership in the two
specified arc sets. The identity of every original arc is retained in a lift.
-/

namespace ArborescenceDistances

open Finset

section Counts

variable {A I : Type*} [DecidableEq I]

/-- The number of arcs of a given class in a selected set. -/
def counts (key : A → I) (S : Finset A) (i : I) : ℕ :=
  (S.filter fun a => key a = i).card

/-- Equal class counts are precisely the orbits of class-preserving permutations. -/
theorem counts_eq_iff_perm [Finite A] (key : A → I) (S T : Finset A) :
    counts key S = counts key T ↔
      ∃ e : Equiv.Perm A, (∀ a, key (e a) = key a) ∧ S.map e.toEmbedding = T := by
  classical
  let := Fintype.ofFinite A
  constructor
  · intro h
    have fibers : ∀ i, ∃ e : Equiv.Perm {a // key a = i},
        ∀ a, (e a).val ∈ T ↔ a.val ∈ S := by
      intro i
      let B := {a // key a = i}
      let P : B → Prop := fun a => a.val ∈ S
      let Q : B → Prop := fun a => a.val ∈ T
      have count (U : Finset A) : Fintype.card {a : B // a.val ∈ U} = counts key U i := by
        let e : {a : B // a.val ∈ U} ≃ (U.filter fun a => key a = i) :=
          { toFun := fun a => ⟨a.val.val, mem_filter.mpr ⟨a.property, a.val.property⟩⟩
            invFun := fun a => ⟨⟨a.val, (mem_filter.mp a.property).2⟩,
              (mem_filter.mp a.property).1⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact (Fintype.card_congr e).trans (Fintype.card_coe _)
      have hcard : Fintype.card {a // P a} = Fintype.card {a // Q a} :=
        (count S).trans ((congrFun h i).trans (count T).symm)
      let eP := Fintype.equivOfCardEq hcard
      let eC := Fintype.equivOfCardEq (Fintype.card_compl_eq_card_compl P Q hcard)
      let e := (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr eP eC).trans (Equiv.sumCompl Q))
      refine ⟨e, fun a => ?_⟩
      by_cases ha : P a
      · have hx : Q (e a) := by
          simpa [e, Equiv.sumCompl_symm_apply_of_pos ha] using (eP ⟨a, ha⟩).property
        exact iff_of_true hx ha
      · have hx : ¬ Q (e a) := by
          simpa [e, Equiv.sumCompl_symm_apply_of_neg ha] using (eC ⟨a, ha⟩).property
        exact iff_of_false hx ha
    choose e he using fibers
    let E : Equiv.Perm A := Equiv.ofFiberEquiv (f := key) (g := key) e
    refine ⟨E, Equiv.ofFiberEquiv_map e, ?_⟩
    have hmem (a : A) : E a ∈ T ↔ a ∈ S := he (key a) ⟨a, rfl⟩
    ext a
    rw [mem_map_equiv, ← hmem (E.symm a), E.apply_symm_apply]
  · rintro ⟨e, he, rfl⟩
    funext i
    have hm : (S.map e.toEmbedding).filter (fun a => key a = i) =
        (S.filter fun a => key a = i).map e.toEmbedding := by
      ext a
      simp only [mem_filter, mem_map_equiv]
      have h := he (e.symm a)
      rw [e.apply_symm_apply] at h
      rw [h]
    simp [counts, hm]

/-- Class refinement by two endpoint membership bits makes each endpoint a singleton orbit. -/
theorem refined_counts_pin [Finite A] [DecidableEq A] (key : A → I)
    (S T U : Finset A) (h : counts (fun a => (key a, decide (a ∈ S), decide (a ∈ T))) S =
      counts (fun a => (key a, decide (a ∈ S), decide (a ∈ T))) U) : U = S := by
  obtain ⟨e, he, hmap⟩ := (counts_eq_iff_perm _ _ _).mp h
  have hs (a : A) : e a ∈ S ↔ a ∈ S := by
    simpa using congrArg (fun x : I × Bool × Bool => x.2.1) (he a)
  ext a
  rw [← hmap, mem_map_equiv, ← hs (e.symm a), e.apply_symm_apply]

end Counts

section Lift

variable {X Y : Type*} (edge : X → X → Prop) (q : X → Y)

/-- Adjacency of two different count vectors witnessed by an original exchange. -/
def QuotEdge (u v : Y) : Prop :=
  u ≠ v ∧ ∃ s t, q s = u ∧ q t = v ∧ edge s t

/-- A walk with length bounded by `n`. -/
def Within (n : ℕ) (s t : X) : Prop := ∃ m ≤ n, Walk edge m s t

theorem project_quotient {n : ℕ} {s t : X} (p : Walk edge n s t) :
    Within (QuotEdge edge q) n (q s) (q t) := by
  induction p with
  | nil s => exact ⟨0, le_rfl, Walk.refl _⟩
  | @cons w n s u v step _ ih =>
      obtain ⟨rfl, e⟩ := step
      obtain ⟨m, hm, p⟩ := ih
      by_cases h : q s = q u
      · exact ⟨m, hm.trans (Nat.le_add_left n 1), h.symm ▸ p⟩
      · exact ⟨1 + m, Nat.add_le_add_left hm 1,
          TokenSlidingDistances.Walk.cons ⟨rfl, h, s, u, rfl, rfl, e⟩ p⟩

/-- If each quotient edge lifts at every representative, so does every quotient walk. -/
theorem lift_quotient (liftEdge : ∀ s y, QuotEdge edge q (q s) y → ∃ t, edge s t ∧ q t = y)
    {n : ℕ} {u v : Y} (p : Walk (QuotEdge edge q) n u v) :
    ∀ s, q s = u → ∃ t, Walk edge n s t ∧ q t = v := by
  induction p with
  | nil => exact fun s hs => ⟨s, Walk.refl _, hs⟩
  | @cons w n u y v step _ ih =>
      obtain ⟨rfl, e⟩ := step
      intro s hs
      obtain ⟨x, hx, hqx⟩ := liftEdge s y (hs.symm ▸ e)
      obtain ⟨t, ht, hqt⟩ := ih x hqx
      exact ⟨t, TokenSlidingDistances.Walk.cons ⟨rfl, hx⟩ ht, hqt⟩

/-- A singleton target fiber gives equality of bounded reachability and hence shortest lengths. -/
theorem quotient_within_iff (liftEdge : ∀ s y,
    QuotEdge edge q (q s) y → ∃ t, edge s t ∧ q t = y)
    {n : ℕ} {s t : X} (pin : ∀ x, q x = q t → x = t) :
    Within edge n s t ↔ Within (QuotEdge edge q) n (q s) (q t) := by
  constructor
  · rintro ⟨m, h, p⟩
    obtain ⟨l, hl, p'⟩ := project_quotient edge q p
    exact ⟨l, hl.trans h, p'⟩
  · rintro ⟨m, h, p⟩
    obtain ⟨x, hx, hq⟩ := lift_quotient edge q liftEdge p s rfl
    exact ⟨m, h, pin x hq ▸ hx⟩

end Lift

end ArborescenceDistances
