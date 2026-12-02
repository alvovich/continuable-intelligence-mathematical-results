import ArborescenceDistances.Distance
import Mathlib.Data.ENat.BigOperators
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.Extension.Linear

/-!
# Ordered strongly connected components of the original digraph
-/

namespace ArborescenceDistances

open Relation Finset

universe u v

variable {V : Type u} {A : Type v}

/-- Reachability through original arc identifiers, with no block labels supplied. -/
abbrev FullReaches (tail head : A → V) : V → V → Prop :=
  ReflTransGen (fun x y => ∃ a, tail a = x ∧ head a = y)

private theorem finite_preorder_numbering (X : Type*) [Preorder X] [Finite X] [Nonempty X] :
    ∃ (b : ℕ) (index : X → Fin (b + 1)), Function.Surjective index ∧ Monotone index ∧
      ∀ x y, index x = index y ↔ x ≤ y ∧ y ≤ x := by
  classical
  let C := Antisymmetrization X (· ≤ ·)
  let q : X → C := toAntisymmetrization (· ≤ ·)
  have q_surj : Function.Surjective q :=
    fun c => ⟨ofAntisymmetrization (· ≤ ·) c, toAntisymmetrization_ofAntisymmetrization _ c⟩
  let g : C →o LinearExtension C := toLinearExtension
  have g_inj : Function.Injective g := fun _ _ h => h
  have g_surj : Function.Surjective g := fun x => ⟨x, rfl⟩
  let : Finite (LinearExtension C) := Finite.of_surjective (g ∘ q) (g_surj.comp q_surj)
  let : Nonempty (LinearExtension C) := ⟨g (q (Classical.choice ‹Nonempty X›))⟩
  let : Fintype (LinearExtension C) := Fintype.ofFinite _
  let b := Fintype.card (LinearExtension C) - 1
  have hb : Fintype.card (LinearExtension C) = b + 1 :=
    (Nat.sub_add_cancel (Fintype.card_pos (α := LinearExtension C))).symm
  let e := (Fintype.orderIsoFinOfCardEq (LinearExtension C) hb).symm
  refine ⟨b, e ∘ g ∘ q, e.surjective.comp (g_surj.comp q_surj), ?_, ?_⟩
  · intro x y h
    exact e.monotone (g.monotone ((toAntisymmetrization_le_toAntisymmetrization_iff).mpr h))
  · intro x y
    change e (g (q x)) = e (g (q y)) ↔ x ≤ y ∧ y ≤ x
    rw [e.injective.eq_iff, g_inj.eq_iff]
    constructor
    · intro h
      exact ⟨toAntisymmetrization_le_toAntisymmetrization_iff.mp h.le,
        toAntisymmetrization_le_toAntisymmetrization_iff.mp h.ge⟩
    · intro h
      exact le_antisymm (toAntisymmetrization_le_toAntisymmetrization_iff.mpr h.1)
        (toAntisymmetrization_le_toAntisymmetrization_iff.mpr h.2)

/-- Every finite nonempty graph has a surjective topological numbering by its actual SCCs. -/
theorem exists_ordered_scc_digraph [Finite V] [Nonempty V] (tail head : A → V) :
    ∃ (b : ℕ) (D : Digraph V A b), D.tail = tail ∧ D.head = head ∧
      ∀ x y, D.block x = D.block y ↔ FullReaches tail head x y ∧ FullReaches tail head y x := by
  let : Preorder V :=
    { le := FullReaches tail head
      le_refl _ := .refl
      le_trans _ _ _ := ReflTransGen.trans }
  obtain ⟨b, index, surj, mono, fibers⟩ := finite_preorder_numbering V
  exact ⟨b, ⟨tail, head, index, surj, fun a => mono (ReflTransGen.single ⟨a, rfl, rfl⟩)⟩,
    rfl, rfl, fibers⟩



/-- The minimal move count, or infinity when no route exists. -/
noncomputable def routeDistance {X : Type*} (edge : X → X → Prop) (x y : X) : ℕ∞ :=
  open scoped Classical in
  if h : ∃ n, Walk edge n x y then ↑(Nat.find h) else ⊤

theorem routeDistance_eq_top_iff {X : Type*} {edge : X → X → Prop} {x y : X} :
    routeDistance edge x y = ⊤ ↔ ¬ ∃ n, Walk edge n x y := by
  classical
  by_cases h : ∃ n, Walk edge n x y <;> simp [routeDistance, h]

theorem routeDistance_eq_natCast {X : Type*} {edge : X → X → Prop} {x y : X} {n : ℕ}
    (h : Shortest edge n x y) : routeDistance edge x y = ↑n := by
  classical
  have hwalk : ∃ m, Walk edge m x y := ⟨n, h.1⟩
  rw [routeDistance, dif_pos hwalk]
  exact congrArg (fun m : ℕ => (m : ℕ∞))
    (le_antisymm (Nat.find_min' hwalk h.1) (h.2 _ (Nat.find_spec hwalk)))

section Input

variable [DecidableEq V]

/-- A spanning out-arborescence stated on the arc-identified input. -/
def InputTree (tail head : A → V) (S : Finset A) (r : V) : Prop :=
  (∀ v, (S.filter fun a => head a = v).card = if v = r then 0 else 1) ∧
    ∀ v, ReflTransGen (fun x y => ∃ a ∈ S, tail a = x ∧ head a = y) r v

/-- Exactly the input arc sets decomposable into k allowed spanning out-arborescences. -/
def InputFeasible (tail head : A → V) (k : ℕ) (fixed : Option V) (S : Finset A) : Prop :=
  ∃ pieces : Fin k → Finset A, Partition S pieces ∧
    ∀ i, ∃ r, (∀ v, fixed = some v → r = v) ∧ InputTree tail head (pieces i) r

/-- Exchange states depend on the original input alone. -/
abbrev InputState (tail head : A → V) (k : ℕ) (fixed : Option V) :=
  {S : Finset A // InputFeasible tail head k fixed S}

namespace Digraph

variable {b : ℕ} (D : Digraph V A b)

theorem tree_iff_input {S : Finset A} {r : V} :
    D.Tree S r ↔ InputTree D.tail D.head S r :=
  ⟨fun h => ⟨h.indegree, h.reaches⟩, fun h => ⟨h.1, h.2⟩⟩

theorem feasible_iff_input {k : ℕ} {fixed : Option V} {S : Finset A} :
    D.Feasible k fixed S ↔ InputFeasible D.tail D.head k fixed S := by
  unfold Feasible InputFeasible RootAllowed
  simp only [D.tree_iff_input]

variable [DecidableEq A] [Finite V]

/-- The input and ordered presentations have the same selected arc sets. -/
def inputStateEquiv (k : ℕ) (fixed : Option V) :
    InputState D.tail D.head k fixed ≃ D.State k fixed where
  toFun S := ⟨S.1, D.feasible_iff_input.mpr S.2⟩
  invFun S := ⟨S.1, D.feasible_iff_input.mp S.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Split the input state by the original heads. -/
noncomputable def inputSplit (k : ℕ) (fixed : Option V) :
    InputState D.tail D.head k fixed ≃ ((c : Fin (b + 1)) → D.LocalState k fixed c) :=
  (D.inputStateEquiv k fixed).trans (D.feasibleEquiv k fixed)

theorem input_walk_iff_local {k : ℕ} {fixed : Option V} {n : ℕ}
    {S T : InputState D.tail D.head k fixed} :
    Walk (fun u v : InputState D.tail D.head k fixed => Exchange u.1 v.1) n S T ↔
      ∃ lengths : Fin (b + 1) → ℕ, (∑ c, lengths c) = n ∧ ∀ c,
        Walk (fun u v : D.LocalState k fixed c => Exchange u.1 v.1) (lengths c)
          (D.inputSplit k fixed S c) (D.inputSplit k fixed T c) := by
  let e := D.inputStateEquiv k fixed
  simp only [inputSplit, Equiv.trans_apply]
  rw [← D.walk_iff_local (S := e S) (T := e T)]
  exact ⟨fun h => h.map e (fun hu => hu), fun h => h.map e.symm (fun hu => hu)⟩

/-- Shortest routes are exactly the sums of the attained shortest factor routes. -/
theorem input_shortest_iff_local {k : ℕ} {fixed : Option V} {n : ℕ}
    {S T : InputState D.tail D.head k fixed} :
    Shortest (fun u v : InputState D.tail D.head k fixed => Exchange u.1 v.1) n S T ↔
      ∃ lengths : Fin (b + 1) → ℕ, (∑ c, lengths c) = n ∧ ∀ c,
        Shortest (fun u v : D.LocalState k fixed c => Exchange u.1 v.1) (lengths c)
          (D.inputSplit k fixed S c) (D.inputSplit k fixed T c) := by
  classical
  constructor
  · intro h
    obtain ⟨l, hsum, hwalk⟩ := D.input_walk_iff_local.mp h.1
    let hasWalk (c : Fin (b + 1)) : ∃ m,
        Walk (fun u v : D.LocalState k fixed c => Exchange u.1 v.1) m
          (D.inputSplit k fixed S c) (D.inputSplit k fixed T c) := ⟨l c, hwalk c⟩
    let d (c : Fin (b + 1)) := Nat.find (hasWalk c)
    have hdwalk (c : Fin (b + 1)) := Nat.find_spec (hasWalk c)
    refine ⟨d, le_antisymm ?_ ?_, fun c => ⟨hdwalk c, fun _ => Nat.find_min' (hasWalk c)⟩⟩
    · exact (sum_le_sum fun c _ => Nat.find_min' (hasWalk c) (hwalk c)).trans_eq hsum
    · exact h.2 _ (D.input_walk_iff_local.mpr ⟨d, rfl, hdwalk⟩)
  · rintro ⟨l, rfl, h⟩
    refine ⟨D.input_walk_iff_local.mpr ⟨l, rfl, fun c => (h c).1⟩, ?_⟩
    intro m p
    obtain ⟨ls, rfl, hp⟩ := D.input_walk_iff_local.mp p
    exact sum_le_sum fun c _ => (h c).2 _ (hp c)

/-- One-step exchange on input states is exactly Cartesian product adjacency. -/
theorem input_exchange_iff_product {k : ℕ} {fixed : Option V}
    (S T : InputState D.tail D.head k fixed) :
    Exchange S.1 T.1 ↔
      ProductEdge (fun c (u v : D.LocalState k fixed c) => Exchange u.1 v.1)
        (D.inputSplit k fixed S) (D.inputSplit k fixed T) := by
  rw [D.exchange_iff_product (D.feasible_iff_input.mpr S.2) (D.feasible_iff_input.mpr T.2)]
  exact ⟨fun ⟨c, he, hs⟩ => ⟨c, he, fun d hd => Subtype.ext (hs d hd)⟩,
    fun ⟨c, he, hs⟩ => ⟨c, he, fun d hd => congrArg Subtype.val (hs d hd)⟩⟩

omit [DecidableEq A] [Finite V] in
/-- Packability with a positive number of trees forces a unique source block. -/
theorem input_source_iff_zero {k : ℕ} {fixed : Option V} {S : Finset A}
    (hk : 0 < k) (hS : InputFeasible D.tail D.head k fixed S) (c : Fin (b + 1)) :
    D.IsSource c ↔ c = 0 := by
  obtain ⟨pieces, _, htrees⟩ := hS
  obtain ⟨r, _, htree⟩ := htrees ⟨0, hk⟩
  exact D.source_iff_zero (D.tree_iff_input.mpr htree) c

omit [DecidableEq A] [Finite V] in
theorem input_root_in_zero {S : Finset A} {r : V}
    (h : InputTree D.tail D.head S r) : D.block r = 0 :=
  D.root_in_zero (D.tree_iff_input.mpr h)

omit [Finite V] in
theorem inputSplit_val {k : ℕ} {fixed : Option V}
    (S : InputState D.tail D.head k fixed) (c : Fin (b + 1)) :
    (D.inputSplit k fixed S c).1 = S.1.filter (fun a => D.block (D.head a) = c) :=
  rfl


/-- The SCC distance sum is exact in the extended naturals, including disconnected states. -/
theorem input_routeDistance_eq_sum {k : ℕ} {fixed : Option V}
    (S T : InputState D.tail D.head k fixed) :
    routeDistance (fun u v : InputState D.tail D.head k fixed => Exchange u.1 v.1) S T =
      ∑ c, routeDistance (fun u v : D.LocalState k fixed c => Exchange u.1 v.1)
        (D.inputSplit k fixed S c) (D.inputSplit k fixed T c) := by
  classical
  let globalEdge := fun u v : InputState D.tail D.head k fixed => Exchange u.1 v.1
  let localEdge (c : Fin (b + 1)) := fun u v : D.LocalState k fixed c => Exchange u.1 v.1
  by_cases h : ∃ n, Walk globalEdge n S T
  · have sh : Shortest globalEdge (Nat.find h) S T :=
      ⟨Nat.find_spec h, fun _ => Nat.find_min' h⟩
    obtain ⟨lengths, hsum, localShortest⟩ := D.input_shortest_iff_local.mp sh
    rw [routeDistance_eq_natCast sh, ← hsum, Nat.cast_sum]
    exact sum_congr rfl (fun c _ => (routeDistance_eq_natCast (localShortest c)).symm)
  · rw [routeDistance_eq_top_iff.mpr h, eq_comm, ENat.sum_eq_top]
    have missing : ∃ c, ¬ ∃ n,
        Walk (localEdge c) n (D.inputSplit k fixed S c) (D.inputSplit k fixed T c) := by
      by_contra! complete
      choose lengths hw using complete
      exact h ⟨∑ c, lengths c, D.input_walk_iff_local.mpr ⟨lengths, rfl, hw⟩⟩
    obtain ⟨c, hc⟩ := missing
    exact ⟨c, mem_univ _, routeDistance_eq_top_iff.mpr hc⟩

end Digraph

/-- SCC factorization and exact extended distance for the original arc-identified input. -/
theorem original_scc_exchange_routes [Finite V] [Nonempty V] [DecidableEq A]
    (tail head : A → V) (k : ℕ) (fixed : Option V) (hk : 0 < k) :
    ∃ (b : ℕ) (D : Digraph V A b)
      (split : InputState tail head k fixed ≃ ((c : Fin (b + 1)) → D.LocalState k fixed c)),
      D.tail = tail ∧ D.head = head ∧
      (∀ x y, D.block x = D.block y ↔ FullReaches tail head x y ∧ FullReaches tail head y x) ∧
      (Nonempty (InputState tail head k fixed) → ∀ c, D.IsSource c ↔ c = 0) ∧
      (∀ (S : Finset A) r, InputTree tail head S r → D.block r = 0) ∧
      (∀ S c, (split S c).1 = S.1.filter (fun a => D.block (head a) = c)) ∧
      (∀ S T, Exchange S.1 T.1 ↔
        ProductEdge (fun c (s t : D.LocalState k fixed c) => Exchange s.1 t.1)
          (split S) (split T)) ∧
      ∀ S T, routeDistance (fun s t : InputState tail head k fixed => Exchange s.1 t.1) S T =
        ∑ c, routeDistance (fun s t : D.LocalState k fixed c => Exchange s.1 t.1)
          (split S c) (split T c) := by
  obtain ⟨b, D, rfl, rfl, fibers⟩ := exists_ordered_scc_digraph tail head
  refine ⟨b, D, D.inputSplit k fixed, rfl, rfl, fibers, ?_,
    fun _ _ h => D.input_root_in_zero h, D.inputSplit_val, D.input_exchange_iff_product,
    D.input_routeDistance_eq_sum⟩
  rintro ⟨S⟩ c
  exact D.input_source_iff_zero hk S.2 c

end Input

end ArborescenceDistances
