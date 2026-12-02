import ArborescenceDistances.Model

/-!
# Product of the feasible arc unions

A packing is an existential partition into labeled trees. The labels are
used for gluing and do not form part of a reconfiguration state.
-/

namespace ArborescenceDistances

open Finset

variable {V A : Type*} {b : ℕ} [DecidableEq V]

/-- The specified family partitions the arc set. -/
structure Partition {I : Type*} (S : Finset A) (pieces : I → Finset A) : Prop where
  covers : ∀ a, a ∈ S ↔ ∃ i, a ∈ pieces i
  unique : ∀ ⦃a i j⦄, a ∈ pieces i → a ∈ pieces j → i = j

theorem Partition.subset {I : Type*} {S : Finset A} {pieces : I → Finset A}
    (h : Partition S pieces) (i : I) : pieces i ⊆ S :=
  fun _ ha => (h.covers _).mpr ⟨i, ha⟩

theorem Partition.card {I : Type*} [Fintype I] {S : Finset A} {pieces : I → Finset A}
    (h : Partition S pieces) : S.card = ∑ i, (pieces i).card := by
  classical
  have eq_union : S = univ.biUnion pieces := by
    ext a
    simpa using h.covers a
  rw [eq_union, card_biUnion]
  intro i _ j _ hij
  exact disjoint_left.mpr fun _ ha hb => hij (h.unique ha hb)

namespace Digraph

variable (D : Digraph V A b)

/-- A root constraint allows all roots, or only one chosen root. -/
def RootAllowed (_D : Digraph V A b) (fixed : Option V) (r : V) : Prop :=
  ∀ v, fixed = some v → r = v

/-- Packability of a state with either a common fixed root or free roots. -/
def Feasible (k : ℕ) (fixed : Option V) (S : Finset A) : Prop :=
  ∃ pieces : Fin k → Finset A, Partition S pieces ∧
    ∀ i, ∃ r, D.RootAllowed fixed r ∧ D.Tree (pieces i) r

/-- Packability of one head block. Outside the first block the root is dummy. -/
def LocalFeasible (k : ℕ) (fixed : Option V) (c : Fin (b + 1)) (S : Finset A) : Prop :=
  ∃ pieces : Fin k → Finset A, Partition S pieces ∧
    ∀ i, ∃ r, (c = 0 → ∃ v, r = some v ∧ D.RootAllowed fixed v) ∧
      D.LocalTree (pieces i) c r

omit [DecidableEq V] in
theorem restrict_partition {I : Type*} {S : Finset A} {pieces : I → Finset A}
    (h : Partition S pieces) (c : Fin (b + 1)) :
    Partition (D.restrict S c) (fun i => D.restrict (pieces i) c) := by
  constructor
  · intro a
    simp only [mem_restrict, h.covers]
    constructor
    · rintro ⟨⟨i, hi⟩, hc⟩
      exact ⟨i, hi, hc⟩
    · rintro ⟨i, hi, hc⟩
      exact ⟨⟨i, hi⟩, hc⟩
  · intro a i j hi hj
    exact h.unique (D.mem_restrict.mp hi).1 (D.mem_restrict.mp hj).1

theorem feasible_restrict {k : ℕ} {fixed : Option V} {S : Finset A}
    (h : D.Feasible k fixed S) (c : Fin (b + 1)) :
    D.LocalFeasible k fixed c (D.restrict S c) := by
  obtain ⟨pieces, part, trees⟩ := h
  refine ⟨fun i => D.restrict (pieces i) c, D.restrict_partition part c, ?_⟩
  intro i
  obtain ⟨r, hr, tree⟩ := trees i
  refine ⟨D.localTail c r, ?_, D.tree_restrict tree c⟩
  rintro rfl
  exact ⟨r, by simp [localTail, D.root_in_zero tree], hr⟩

theorem local_feasible_supported {k : ℕ} {fixed : Option V} {c : Fin (b + 1)}
    {S : Finset A} (h : D.LocalFeasible k fixed c S) (a : A) (ha : a ∈ S) :
    D.block (D.head a) = c := by
  obtain ⟨pieces, part, trees⟩ := h
  obtain ⟨i, hi⟩ := (part.covers a).mp ha
  obtain ⟨_, _, tree⟩ := trees i
  exact tree.supported a hi

/-- Combine local arc subsets without identifying any arc identifiers. -/
def assemble (_D : Digraph V A b) [DecidableEq A]
    (S : Fin (b + 1) → Finset A) : Finset A := univ.biUnion S

variable [DecidableEq A]

omit [DecidableEq V] in
@[simp]
theorem mem_assemble {S : Fin (b + 1) → Finset A} {a : A} :
    a ∈ D.assemble S ↔ ∃ c, a ∈ S c := by
  simp [assemble]

omit [DecidableEq V] in
theorem restrict_assemble {S : Fin (b + 1) → Finset A}
    (supported : ∀ c a, a ∈ S c → D.block (D.head a) = c) (c : Fin (b + 1)) :
    D.restrict (D.assemble S) c = S c := by
  ext a
  simp only [mem_restrict, mem_assemble]
  constructor
  · rintro ⟨⟨e, he⟩, hc⟩
    exact (supported e a he).symm.trans hc ▸ he
  · intro ha
    exact ⟨⟨c, ha⟩, supported c a ha⟩

omit [DecidableEq V] in
@[simp]
theorem assemble_restrict (S : Finset A) : D.assemble (D.restrict S) = S := by
  ext a
  simp only [mem_assemble, mem_restrict]
  exact ⟨fun ⟨_, ha, _⟩ => ha, fun ha => ⟨_, ha, rfl⟩⟩

omit [DecidableEq A] in
/-- Local packing witnesses glue label by label, with no compatibility condition on their labels. -/
theorem feasible_glue {k : ℕ} {fixed : Option V} {S : Finset A}
    (h : ∀ c, D.LocalFeasible k fixed c (D.restrict S c)) : D.Feasible k fixed S := by
  classical
  choose pieces hpart htrees using h
  choose roots hallowed htree using htrees
  have supported : ∀ (i : Fin k) c a, a ∈ pieces c i → D.block (D.head a) = c :=
    fun i c a ha => (htree c i).supported a ha
  refine ⟨fun i => D.assemble fun c => pieces c i, ?_, ?_⟩
  · constructor
    · intro a
      simp only [mem_assemble]
      constructor
      · intro ha
        have hr : a ∈ D.restrict S (D.block (D.head a)) := D.mem_restrict.mpr ⟨ha, rfl⟩
        obtain ⟨i, hi⟩ := ((hpart _).covers a).mp hr
        exact ⟨i, _, hi⟩
      · rintro ⟨i, c, ha⟩
        exact (D.mem_restrict.mp (((hpart c).covers a).mpr ⟨i, ha⟩)).1
    · intro a i j hi hj
      obtain ⟨c, hc⟩ := D.mem_assemble.mp hi
      obtain ⟨e, he⟩ := D.mem_assemble.mp hj
      have hce : c = e := (supported i c a hc).symm.trans (supported j e a he)
      subst e
      exact (hpart c).unique hc he
  · intro i
    have hroot : ∃ r, D.block r = 0 ∧ roots 0 i = some r := by
      simpa using (htree 0 i).root
    obtain ⟨r, hrroot⟩ := hroot
    obtain ⟨r', hr', hallow⟩ := hallowed 0 i rfl
    have eqr : r = r' := Option.some.inj (hrroot.2.symm.trans hr')
    subst r'
    refine ⟨r, hallow, D.tree_glue ?_⟩
    intro c
    rw [D.restrict_assemble (supported i) c]
    by_cases hc : c = 0
    · subst c
      simpa [localTail, hrroot.1, hrroot.2] using htree 0 i
    · have hnone : roots c i = none := by simpa [hc] using (htree c i).root
      have hrc : D.block r ≠ c := by simpa [hrroot.1] using Ne.symm hc
      simpa [localTail, hrc, hnone] using htree c i

omit [DecidableEq A] in
theorem feasible_iff_local {k : ℕ} {fixed : Option V} {S : Finset A} :
    D.Feasible k fixed S ↔ ∀ c, D.LocalFeasible k fixed c (D.restrict S c) :=
  ⟨D.feasible_restrict, D.feasible_glue⟩

/-- The graph-state bijection underlying the product. -/
noncomputable def feasibleEquiv (k : ℕ) (fixed : Option V) :
    {S : Finset A // D.Feasible k fixed S} ≃
    ((c : Fin (b + 1)) → {S : Finset A // D.LocalFeasible k fixed c S}) where
  toFun S c := ⟨D.restrict S.1 c, D.feasible_restrict S.2 c⟩
  invFun S := ⟨D.assemble fun c => (S c).1, D.feasible_glue fun c => by
    rw [D.restrict_assemble fun e => D.local_feasible_supported (S e).2]
    exact (S c).2⟩
  left_inv S := Subtype.ext (D.assemble_restrict S.1)
  right_inv S := funext fun c =>
    Subtype.ext (D.restrict_assemble (fun e => D.local_feasible_supported (S e).2) c)

end Digraph
end ArborescenceDistances
