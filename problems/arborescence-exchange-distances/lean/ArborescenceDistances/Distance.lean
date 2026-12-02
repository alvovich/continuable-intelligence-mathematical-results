import ArborescenceDistances.Exchange
import ArborescenceDistances.WalkModel

/-!
# Exact distance in the Cartesian product

The path-length statement includes disconnected pairs. All lengths are
actual move counts. A shortest-distance formula follows by minimization.
-/

namespace ArborescenceDistances

open Finset

/-- A walk of exactly the specified length, using the exact-cost walk with unit edge costs. -/
abbrev Walk {X : Type*} (edge : X → X → Prop) : ℕ → X → X → Prop :=
  TokenSlidingDistances.Walk (fun w u v ↦ w = 1 ∧ edge u v)

theorem Walk.refl {X : Type*} {edge : X → X → Prop} (x : X) : Walk edge 0 x x :=
  TokenSlidingDistances.Walk.nil x

theorem Walk.snoc {X : Type*} {edge : X → X → Prop}
    {n : ℕ} {x y z : X} (p : Walk edge n x y) (q : edge y z) : Walk edge (n + 1) x z := by
  have step : Walk edge 1 y z := TokenSlidingDistances.Walk.cons ⟨rfl, q⟩ (.nil z)
  exact TokenSlidingDistances.Walk.append p step

theorem Walk.append {X : Type*} {edge : X → X → Prop} {m n : ℕ} {x y z : X}
    (p : Walk edge m x y) (q : Walk edge n y z) : Walk edge (m + n) x z :=
  TokenSlidingDistances.Walk.append p q

theorem Walk.map {X Y : Type*} {edge : X → X → Prop} {edge' : Y → Y → Prop}
    {n : ℕ} {x y : X} (p : Walk edge n x y) (f : X → Y)
    (h : ∀ {u v}, edge u v → edge' (f u) (f v)) : Walk edge' n (f x) (f y) := by
  induction p with
  | nil => exact Walk.refl _
  | cons e _ ih => exact TokenSlidingDistances.Walk.cons ⟨e.1, h e.2⟩ ih

section Product

variable {I : Type*} {X : I → Type*} [DecidableEq I] [Fintype I]
variable {edge : ∀ c, X c → X c → Prop}

omit [DecidableEq I] in
theorem product_walk_project {n : ℕ} {s t : (c : I) → X c}
    (p : Walk (ProductEdge edge) n s t) :
    ∃ lengths : I → ℕ, (∑ c, lengths c) = n ∧ ∀ c, Walk (edge c) (lengths c) (s c) (t c) := by
  classical
  induction p with
  | nil s => exact ⟨fun _ => 0, by simp, fun _ => Walk.refl _⟩
  | @cons w n s u v step _ ih =>
      obtain ⟨lengths, hs, localWalks⟩ := ih
      obtain ⟨rfl, c, hc, other⟩ := step
      refine ⟨fun e => lengths e + if e = c then 1 else 0, ?_, ?_⟩
      · simp [sum_add_distrib, hs, Nat.add_comm]
      · intro e
        by_cases he : e = c
        · subst e
          have h : Walk (edge c) (1 + lengths c) (s c) (v c) :=
            TokenSlidingDistances.Walk.cons ⟨rfl, hc⟩ (localWalks c)
          simpa [Nat.add_comm] using h
        · simpa [he, ← other e he] using localWalks e

omit [Fintype I] in
theorem product_walk_at {c : I} {s : (e : I) → X e} {x y : X c} {n : ℕ}
    (p : Walk (edge c) n x y) :
    Walk (ProductEdge edge) n (Function.update s c x) (Function.update s c y) := by
  apply p.map (Function.update s c)
  intro u v h
  refine ⟨c, by simpa using h, ?_⟩
  intro e he
  simp [Function.update_of_ne he]

omit [Fintype I] in
theorem product_walk_subset (J : Finset I) {s t : (c : I) → X c} {lengths : I → ℕ}
    (p : ∀ c ∈ J, Walk (edge c) (lengths c) (s c) (t c)) :
    Walk (ProductEdge edge) (∑ c ∈ J, lengths c) s (fun c => if c ∈ J then t c else s c) := by
  induction J using Finset.induction_on with
  | empty => simpa using Walk.refl (edge := ProductEdge edge) s
  | @insert c J hne ih =>
      let u (e : I) := if e ∈ J then t e else s e
      have hprev : Walk (ProductEdge edge) (∑ e ∈ J, lengths e) s u :=
        ih fun e he => p e (mem_insert_of_mem he)
      have hlast := product_walk_at (s := u) (p c (mem_insert_self c J))
      have hstart : Function.update u c (s c) = u := by
        funext e
        by_cases he : e = c
        · subst e
          simp [u, hne]
        · simp [Function.update_of_ne he]
      have hend : Function.update u c (t c) = fun e => if e ∈ insert c J then t e else s e := by
        funext e
        by_cases he : e = c
        · subst e
          simp
        · simp [u, he]
      rw [hstart, hend] at hlast
      simpa [sum_insert hne, Nat.add_comm] using hprev.append hlast

omit [DecidableEq I] in
/-- Exact path lengths are the sums of exact factor path lengths. -/
theorem product_walk_iff {n : ℕ} {s t : (c : I) → X c} :
    Walk (ProductEdge edge) n s t ↔
      ∃ lengths : I → ℕ, (∑ c, lengths c) = n ∧ ∀ c, Walk (edge c) (lengths c) (s c) (t c) := by
  classical
  refine ⟨product_walk_project, ?_⟩
  rintro ⟨lengths, rfl, localWalks⟩
  simpa using product_walk_subset univ (fun c _ => localWalks c)

/-- `n` is an attained walk length and no smaller length is attainable. -/
def Shortest {Y : Type*} (r : Y → Y → Prop) (n : ℕ) (s t : Y) : Prop :=
  TokenSlidingDistances.ExactDistance (fun w u v ↦ w = 1 ∧ r u v) s t n

omit [DecidableEq I] in
theorem product_shortest {s t : (c : I) → X c} {d : I → ℕ}
    (h : ∀ c, Shortest (edge c) (d c) (s c) (t c)) :
    Shortest (ProductEdge edge) (∑ c, d c) s t := by
  refine ⟨product_walk_iff.mpr ⟨d, rfl, fun c => (h c).1⟩, ?_⟩
  intro m p
  obtain ⟨lengths, rfl, hp⟩ := product_walk_project p
  exact sum_le_sum fun c _ => (h c).2 _ (hp c)

end Product

namespace Digraph

variable {V A : Type*} {b : ℕ} [DecidableEq V] [DecidableEq A] [Finite V]
variable (D : Digraph V A b)

abbrev State (k : ℕ) (fixed : Option V) := {S : Finset A // D.Feasible k fixed S}

abbrev LocalState (k : ℕ) (fixed : Option V) (c : Fin (b + 1)) :=
  {S : Finset A // D.LocalFeasible k fixed c S}

/-- A path bound in the original graph splits as exact path lengths in the factors. -/
theorem walk_iff_local {k : ℕ} {fixed : Option V} {n : ℕ} {S T : D.State k fixed} :
    Walk (fun u v : D.State k fixed => Exchange u.1 v.1) n S T ↔
      ∃ lengths : Fin (b + 1) → ℕ, (∑ c, lengths c) = n ∧ ∀ c,
        Walk (fun u v : D.LocalState k fixed c => Exchange u.1 v.1) (lengths c)
          (D.feasibleEquiv k fixed S c) (D.feasibleEquiv k fixed T c) := by
  let edge := fun c (u v : D.LocalState k fixed c) => Exchange u.1 v.1
  let equiv := D.feasibleEquiv k fixed
  have transport (u v : D.State k fixed) :
      Exchange u.1 v.1 ↔ ProductEdge edge (equiv u) (equiv v) := by
    rw [D.exchange_iff_product u.2 v.2]
    exact ⟨fun ⟨c, he, hother⟩ => ⟨c, he, fun d hd => Subtype.ext (hother d hd)⟩,
      fun ⟨c, he, hother⟩ => ⟨c, he, fun d hd => congrArg Subtype.val (hother d hd)⟩⟩
  rw [← product_walk_iff (edge := edge)]
  refine ⟨fun p ↦ TokenSlidingDistances.Walk.map p equiv (fun {w u v} h ↦
    ⟨h.1, (transport u v).mp h.2⟩), ?_⟩
  intro p
  have h : Walk (fun u v : D.State k fixed => Exchange u.1 v.1) n
      (equiv.symm (equiv S)) (equiv.symm (equiv T)) := by
    apply TokenSlidingDistances.Walk.map p equiv.symm
    intro _ u v huv
    refine ⟨huv.1, (transport (equiv.symm u) (equiv.symm v)).mpr ?_⟩
    simpa using huv.2
  simpa using h

/-- A sum of factor shortest lengths is the original shortest length. -/
theorem shortest_eq_sum {k : ℕ} {fixed : Option V} {S T : D.State k fixed}
    {lengths : Fin (b + 1) → ℕ}
    (h : ∀ c, Shortest (fun u v : D.LocalState k fixed c => Exchange u.1 v.1) (lengths c)
      (D.feasibleEquiv k fixed S c) (D.feasibleEquiv k fixed T c)) :
    Shortest (fun u v : D.State k fixed => Exchange u.1 v.1) (∑ c, lengths c) S T := by
  refine ⟨D.walk_iff_local.mpr ⟨lengths, rfl, fun c => (h c).1⟩, ?_⟩
  intro m p
  obtain ⟨ls, rfl, hp⟩ := D.walk_iff_local.mp p
  exact sum_le_sum fun c _ => (h c).2 _ (hp c)

end Digraph
end ArborescenceDistances
