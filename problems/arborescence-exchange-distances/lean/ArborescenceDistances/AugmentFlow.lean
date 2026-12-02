import ArborescenceDistances.CutFlow

/-! # A residual path augments a unit flow by exactly one -/

namespace ArborescenceDistances

open Finset

variable {A V : Type*} [LinearOrder A] [DecidableEq V] (tail head : A → V)

private theorem augmentAlong_complete {S U : Finset A} {p q : V} {n : ℕ} {xs : List V}
    (hU : U ⊆ S) (route : SearchTrace (residualEdge tail head S U) p q n xs)
    (simple : xs.Nodup) :
    ∃ W, augmentAlong tail head S U xs = some W ∧ W ⊆ S ∧
      (∀ X, cutBalance tail head W X =
        cutBalance tail head U X + (cutBit X q - cutBit X p)) ∧
      (∀ a, tail a ∉ xs ∨ head a ∉ xs → (a ∈ W ↔ a ∈ U)) := by
  induction route with
  | stop x =>
    exact ⟨U, rfl, hU, fun X => by rw [sub_self, add_zero], fun _ _ => Iff.rfl⟩
  | @extend p u q n rest h trace ih =>
    obtain ⟨rs, hrs⟩ := trace.first
    have notTail : p ∉ rest := (List.nodup_cons.mp simple).1
    obtain ⟨W, hw, subset, balance, stable⟩ := ih (List.nodup_cons.mp simple).2
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
    have ⟨haS, hf⟩ := residualWitness_correct tail head ha
    have hu : u ∈ rest := by rw [hrs]; exact List.mem_cons_self ..
    have aug {Z : Finset A} (hZ : (if a ∈ U then W.erase a else insert a W) = Z) :
        augmentAlong tail head S U (p :: rest) = some Z := by
      rw [hrs] at hw ⊢
      simp only [augmentAlong_cons_cons, hw, Option.bind_some, ha, Option.map_some, hZ]
    by_cases member : a ∈ U
    · have endpts : head a = p ∧ tail a = u := by
        simpa only [residualPredicate, if_pos member] using hf
      have haW : a ∈ W := (stable a (Or.inr (endpts.1.symm ▸ notTail))).mpr member
      refine ⟨W.erase a, aug (if_pos member), (erase_subset _ _).trans subset, ?_, ?_⟩
      · intro X
        rw [cutBalance_erase tail head haW, balance, endpts.1, endpts.2]
        omega
      · intro e he
        have ne : e ≠ a := by
          intro heq
          subst e
          rcases he with h | h
          · exact h (List.mem_cons_of_mem p (endpts.2.symm ▸ hu))
          · exact h (endpts.1.symm ▸ List.mem_cons_self ..)
        rw [mem_erase, and_iff_right ne]
        exact stable e (he.imp (fun h hm => h (List.mem_cons_of_mem _ hm))
          (fun h hm => h (List.mem_cons_of_mem _ hm)))
    · have endpts : tail a = p ∧ head a = u := by
        simpa only [residualPredicate, if_neg member] using hf
      have haW : a ∉ W := fun hW => member ((stable a (Or.inl (endpts.1.symm ▸ notTail))).mp hW)
      refine ⟨insert a W, aug (if_neg member), insert_subset_iff.mpr ⟨haS, subset⟩, ?_, ?_⟩
      · intro X
        rw [cutBalance_insert tail head haW, balance, endpts.1, endpts.2]
        omega
      · intro e he
        have ne : e ≠ a := by
          intro heq
          subst e
          rcases he with h | h
          · exact h (endpts.1.symm ▸ List.mem_cons_self ..)
          · exact h (List.mem_cons_of_mem p (endpts.2.symm ▸ hu))
        rw [mem_insert, or_iff_right ne]
        exact stable e (he.imp (fun h hm => h (List.mem_cons_of_mem _ hm))
          (fun h hm => h (List.mem_cons_of_mem _ hm)))

/-- A zero-one flow is represented by its original arc subset and its balance on every cut. -/
def UnitFlow (S U : Finset A) (p q : V) (n : ℕ) : Prop :=
  U ⊆ S ∧ ∀ X, cutBalance tail head U X = n * (cutBit X q - cutBit X p)

omit [LinearOrder A] in
theorem unitFlow_empty (S : Finset A) (p q : V) : UnitFlow tail head S ∅ p q 0 := by
  refine ⟨empty_subset _, ?_⟩
  intro X
  simp [cutBalance, enteringArcs]

variable [LinearOrder V] [Fintype V]

/-- Use explicitly searched residual paths and deterministic unit-arc updates. -/
def augmentOnce (S U : Finset A) (p q : V) : Option (Finset A) :=
  (searchTrace (univ : Finset V).sort (residualEdge tail head S U) p q).bind fun result =>
    augmentAlong tail head S U result.2

theorem augmentOnce_complete {S U : Finset A} {p q : V} {n : ℕ}
    (flow : UnitFlow tail head S U p q n)
    (path : ∃ j, Walk (fun x y => residualEdge tail head S U x y = true) j p q) :
    ∃ W, augmentOnce tail head S U p q = some W ∧ UnitFlow tail head S W p q (n + 1) := by
  classical
  have shortest : Shortest (fun x y => residualEdge tail head S U x y = true)
      (Nat.find path) p q := ⟨Nat.find_spec path, fun _ w => Nat.find_min' path w⟩
  obtain ⟨xs, hxs, htrace⟩ := searchTrace_complete (univ : Finset V).sort
    (fun v => (mem_sort (r := (· ≤ ·))).mpr (mem_univ v)) shortest
  obtain ⟨W, hW, support, cut, _⟩ :=
    augmentAlong_complete tail head flow.1 htrace (htrace.nodup_of_shortest shortest)
  refine ⟨W, ?_, support, ?_⟩
  · simp only [augmentOnce, hxs, Option.bind_some, hW]
  · intro X
    rw [cut X, flow.2 X, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

theorem augmentOnce_sound {S U W : Finset A} {p q : V} {n : ℕ}
    (flow : UnitFlow tail head S U p q n)
    (run : augmentOnce tail head S U p q = some W) : UnitFlow tail head S W p q (n + 1) := by
  have path : ∃ j, Walk (fun x y => residualEdge tail head S U x y = true) j p q := by
    by_contra hn
    have he := firstReach_eq_none.mpr hn
    simp only [augmentOnce, searchTrace, he, Option.bind_none] at run
    cases run
  obtain ⟨W', hw', cert⟩ := augmentOnce_complete tail head flow path
  obtain rfl := Option.some.inj (run.symm.trans hw')
  exact cert

end ArborescenceDistances
