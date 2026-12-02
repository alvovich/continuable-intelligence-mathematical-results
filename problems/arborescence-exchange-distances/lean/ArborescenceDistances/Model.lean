import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Head components of a spanning arborescence packing

Arc identifiers are kept in every restriction. The ordered block labels can be
obtained by a topological numbering of the strongly connected components.
-/

namespace ArborescenceDistances

open Relation

universe u v

variable {V : Type u} {A : Type v} {b : ℕ}
variable [DecidableEq V]

/-- An arc-identified digraph and an ordered decomposition into nonempty blocks. -/
structure Digraph (V : Type u) (A : Type v) (b : ℕ) where
  tail : A → V
  head : A → V
  block : V → Fin (b + 1)
  nonemptyBlock : Function.Surjective block
  ordered : ∀ a, block (tail a) ≤ block (head a)

namespace Digraph

variable (D : Digraph V A b)

/-- The arc restriction to a block, indexed by the head of each arc. -/
def restrict (S : Finset A) (c : Fin (b + 1)) : Finset A :=
  S.filter fun a => D.block (D.head a) = c

omit [DecidableEq V] in
@[simp]
theorem mem_restrict {S : Finset A} {c : Fin (b + 1)} {a : A} :
    a ∈ D.restrict S c ↔ a ∈ S ∧ D.block (D.head a) = c := by
  simp [restrict]

/-- The local tail is the original vertex when internal and the dummy root otherwise. -/
def localTail (c : Fin (b + 1)) (u : V) : Option V :=
  if D.block u = c then some u else none

/-- A directed edge witnessed by an original arc in the specified set. -/
def Step (S : Finset A) (u v : V) : Prop :=
  ∃ a ∈ S, D.tail a = u ∧ D.head a = v

/-- A directed edge of a local factor, using the original arc identifier. -/
def LocalStep (S : Finset A) (c : Fin (b + 1)) (u v : Option V) : Prop :=
  ∃ a ∈ S, D.block (D.head a) = c ∧ D.localTail c (D.tail a) = u ∧ some (D.head a) = v

abbrev Reaches (S : Finset A) := ReflTransGen (D.Step S)

abbrev LocalReaches (S : Finset A) (c : Fin (b + 1)) := ReflTransGen (D.LocalStep S c)

/-- An arc belongs to a tree's unique incoming set at its head. -/
def Incoming (S : Finset A) (v : V) : Finset A :=
  S.filter fun a => D.head a = v

@[simp]
theorem mem_incoming {S : Finset A} {v : V} {a : A} :
    a ∈ D.Incoming S v ↔ a ∈ S ∧ D.head a = v := by
  simp [Incoming]

/-- The indegree and reachability characterization of an out-arborescence. -/
structure Tree (S : Finset A) (r : V) : Prop where
  indegree : ∀ v, (D.Incoming S v).card = if v = r then 0 else 1
  reaches : ∀ v, D.Reaches S r v

/-- Local trees have no dummy vertex in block zero. All other local roots are dummy. -/
structure LocalTree (S : Finset A) (c : Fin (b + 1)) (r : Option V) : Prop where
  root : if c = 0 then ∃ u, D.block u = c ∧ r = some u else r = none
  supported : ∀ a ∈ S, D.block (D.head a) = c
  indegree : ∀ v, D.block v = c → (D.Incoming S v).card = if some v = r then 0 else 1
  reaches : ∀ v, D.block v = c → D.LocalReaches S c r (some v)

omit [DecidableEq V] in
theorem reaches_block_le {S : Finset A} {u v : V} (p : D.Reaches S u v) :
    D.block u ≤ D.block v := by
  induction p with
  | refl => exact le_rfl
  | tail _ edge ih =>
      obtain ⟨a, _, rfl, rfl⟩ := edge
      exact ih.trans (D.ordered a)

theorem root_in_zero {S : Finset A} {r : V} (h : D.Tree S r) : D.block r = 0 := by
  obtain ⟨v, hv⟩ := D.nonemptyBlock 0
  have hle := D.reaches_block_le (h.reaches v)
  rw [hv] at hle
  exact le_antisymm hle (Fin.zero_le _)


/-- A source block has no arc entering from a different block. -/
def IsSource (c : Fin (b + 1)) : Prop :=
  ∀ a, D.block (D.head a) = c → D.block (D.tail a) = c

omit [DecidableEq V] in
theorem zero_is_source : D.IsSource 0 := by
  intro a ha
  exact le_antisymm (ha ▸ D.ordered a) (Fin.zero_le _)

omit [DecidableEq V] in
theorem reaches_source {S : Finset A} {u v : V} (p : D.Reaches S u v)
    {c : Fin (b + 1)} (h : D.IsSource c) (hv : D.block v = c) : D.block u = c := by
  induction p with
  | refl => exact hv
  | tail _ edge ih =>
      obtain ⟨a, _, rfl, rfl⟩ := edge
      exact ih (h a hv)

/-- Feasibility of one spanning tree forces the first block to be the unique source. -/
theorem source_iff_zero {S : Finset A} {r : V} (tree : D.Tree S r) (c : Fin (b + 1)) :
    D.IsSource c ↔ c = 0 := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := D.nonemptyBlock c
    exact (D.reaches_source (tree.reaches v) h hv).symm.trans (D.root_in_zero tree)
  · rintro rfl
    exact D.zero_is_source

theorem incoming_restrict {S : Finset A} {c : Fin (b + 1)} {u : V}
    (hu : D.block u = c) : D.Incoming (D.restrict S c) u = D.Incoming S u := by
  ext a
  simp only [mem_incoming, mem_restrict]
  constructor
  · rintro ⟨⟨ha, _⟩, hh⟩
    exact ⟨ha, hh⟩
  · rintro ⟨ha, hh⟩
    exact ⟨⟨ha, hh ▸ hu⟩, hh⟩

omit [DecidableEq V] in
theorem localize_path {S : Finset A} {u v : V} (p : D.Reaches S u v)
    {c : Fin (b + 1)} (hv : D.block v = c) :
    D.LocalReaches (D.restrict S c) c (D.localTail c u) (some v) := by
  induction p with
  | refl => simpa [localTail, hv] using
      (ReflTransGen.refl : D.LocalReaches (D.restrict S c) c (some u) (some u))
  | @tail w v p edge ih =>
      obtain ⟨a, ha, htail, hhead⟩ := edge
      have ha' : a ∈ D.restrict S c := (D.mem_restrict).mpr ⟨ha, hhead ▸ hv⟩
      have step : D.LocalStep (D.restrict S c) c (D.localTail c w) (some v) :=
        ⟨a, ha', hhead ▸ hv, congrArg (D.localTail c) htail, congrArg some hhead⟩
      by_cases hw : D.block w = c
      · exact (ih hw).tail (by simpa [localTail, hw] using step)
      · have hle := D.reaches_block_le p
        have hlt : D.block w < c := by
          have hle' : D.block w ≤ c := by simpa [htail, hhead, hv] using D.ordered a
          exact lt_of_le_of_ne hle' hw
        have hu : D.block u ≠ c := ne_of_lt (lt_of_le_of_lt hle hlt)
        simpa [localTail, hw, hu] using ReflTransGen.single step

theorem tree_restrict {S : Finset A} {r : V} (T : D.Tree S r) (c : Fin (b + 1)) :
    D.LocalTree (D.restrict S c) c (D.localTail c r) := by
  have hr := D.root_in_zero T
  constructor
  · split_ifs with hc
    · exact ⟨r, hr.trans hc.symm, by simp [localTail, hr, hc]⟩
    · simp [localTail, hr, Ne.symm hc]
  · intro a ha
    exact (D.mem_restrict.mp ha).2
  · intro v hv
    rw [D.incoming_restrict hv, T.indegree]
    by_cases h : v = r
    · subst v
      simp [localTail, hv]
    · by_cases hrc : D.block r = c <;> simp [localTail, hrc, h]
  · intro v hv
    exact D.localize_path (T.reaches v) hv

omit [DecidableEq V] in
theorem lift_local_path {S X : Finset A} (hSX : S ⊆ X) {c : Fin (b + 1)}
    {r : V} {u v : Option V} (p : D.LocalReaches S c u v)
    (hu : ∀ w, u = some w → D.Reaches X r w)
    (hbelow : ∀ a ∈ S, D.block (D.tail a) ≠ c → D.Reaches X r (D.tail a)) :
    ∀ w, v = some w → D.Reaches X r w := by
  induction p with
  | refl => exact hu
  | tail _ step ih =>
      rintro w rfl
      obtain ⟨a, ha, _, htail, hhead⟩ := step
      cases hhead
      have p' : D.Reaches X r (D.tail a) := by
        by_cases hc : D.block (D.tail a) = c
        · exact ih _ (by simpa [localTail, hc] using htail.symm)
        · exact hbelow a ha hc
      exact p'.tail ⟨a, hSX ha, rfl, rfl⟩

/-- A family of local trees glues after restoring all original arc tails. -/
theorem tree_glue {S : Finset A} {r : V}
    (localTrees : ∀ c, D.LocalTree (D.restrict S c) c (D.localTail c r)) :
    D.Tree S r := by
  constructor
  · intro v
    rw [← D.incoming_restrict (S := S) (c := D.block v) rfl,
      (localTrees (D.block v)).indegree v rfl]
    by_cases h : v = r
    · subst v
      simp [localTail]
    · by_cases hrc : D.block r = D.block v <;> simp [localTail, hrc, h]
  · have hreach : ∀ n : ℕ, ∀ v, (D.block v).val = n → D.Reaches S r v := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
          intro v hv
          apply D.lift_local_path (fun _ ha => (D.mem_restrict.mp ha).1)
            ((localTrees (D.block v)).reaches v rfl) _ _ v rfl
          · intro u hu
            by_cases hc : D.block r = D.block v
            · have hru : r = u := by simpa [localTail, hc] using hu
              subst u
              exact .refl
            · simp [localTail, hc] at hu
          · intro a ha hne
            have hlt : (D.block (D.tail a)).val < n := by
              have hle := D.ordered a
              rw [(D.mem_restrict.mp ha).2] at hle
              have hb : D.block (D.tail a) < D.block v := lt_of_le_of_ne hle hne
              exact hv ▸ hb
            exact ih _ hlt _ rfl
    exact fun v => hreach _ v rfl

end Digraph

end ArborescenceDistances
