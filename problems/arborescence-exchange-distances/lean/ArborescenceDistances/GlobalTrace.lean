import ArborescenceDistances.GlobalSearch
import ArborescenceDistances.BreadthTrace

/-! # Recover a certified shortest sequence of original arc sets -/

namespace ArborescenceDistances

open Finset

section ArcSets
variable {A : Type*} [LinearOrder A] [Fintype A]

/-- The explicit arc pairs eligible for a one-arc exchange. -/
def arcNeighbors (X : Finset A) : List (Finset A) :=
  X.sort.flatMap fun a => (univ \ X).sort.map fun e => insert e (X.erase a)

theorem mem_arcNeighbors {X U : Finset A} : U ∈ arcNeighbors X ↔ Exchange X U := by
  simp only [arcNeighbors, List.mem_flatMap, mem_sort, List.mem_map, mem_sdiff, mem_univ, true_and,
    exchange_iff_erase_insert]
  constructor
  · rintro ⟨a, ha, e, he, hu⟩
    exact ⟨a, ha, e, he, hu.symm⟩
  · rintro ⟨a, ha, e, he, hu⟩
    exact ⟨a, ha, e, he, hu.symm⟩

theorem arcNeighbors_length (X : Finset A) : (arcNeighbors X).length ≤ Fintype.card A ^ 2 := by
  simp only [arcNeighbors, List.length_flatMap, List.length_map, length_sort]
  rw [List.map_const', List.sum_replicate, length_sort, nsmul_eq_mul, pow_two]
  simpa only [Nat.cast_id] using Nat.mul_le_mul (card_le_univ X) (card_le_univ (univ \ X))

/-- Boolean adjacency on two original arc sets. -/
def arcExchangeBool (P Q : Finset A) : Bool :=
  decide ((P \ Q).card = 1 ∧ (Q \ P).card = 1)

omit [Fintype A] in
theorem arcExchangeBool_iff {P Q : Finset A} : arcExchangeBool P Q = true ↔ Exchange P Q :=
  iff_of_eq decide_eq_true_eq

end ArcSets

namespace Digraph
variable {V A : Type*} {b : ℕ} (D : Digraph V A b)
variable [LinearOrder V] [Fintype V] [LinearOrder A] [Fintype A]

/-- Test all factors, keeping the polynomial dependence on the number of components explicit. -/
def splitAccept (k : ℕ) (fixed : Option V) (S : Finset A) : Bool :=
  (List.finRange (b + 1)).all fun c => D.localAcceptPoly D.sourceBase c (D.restrict S c) k fixed

omit [Fintype A] in
theorem splitAccept_correct {k : ℕ} {fixed : Option V}
    (fixed_in : ∀ v, fixed = some v → D.block v = 0) (S : Finset A) :
    D.splitAccept k fixed S = true ↔ InputFeasible D.tail D.head k fixed S := by
  rw [← D.feasible_iff_input, D.feasible_iff_local]
  simp only [splitAccept, List.all_eq_true, List.mem_finRange, forall_const,
    D.localAcceptPoly_correct D.sourceBase (fun _ ha => D.mem_restrict.mp ha |>.2) fixed_in]

/-- Pick a certified feasible swap that reduces the exact remaining distance by one. -/
def nextOnShortest (k : ℕ) (fixed : Option V) (T X : Finset A) (n : ℕ) : Option (Finset A) :=
  (arcNeighbors X).find? fun U =>
    D.splitAccept k fixed U && decide (D.shortestLength k fixed U T = some n)

theorem nextOnShortest_complete {k n : ℕ} {fixed : Option V} (hk : 0 < k)
    (X T : InputState D.tail D.head k fixed)
    (h : Shortest (fun u v : InputState D.tail D.head k fixed => Exchange u.1 v.1) (n + 1) X T) :
    ∃ U : InputState D.tail D.head k fixed,
      D.nextOnShortest k fixed T.1 X.1 n = some U.1 ∧ Exchange X.1 U.1 ∧
        Shortest (fun u v : InputState D.tail D.head k fixed => Exchange u.1 v.1) n U T := by
  have findNext :
      ∃ U : InputState D.tail D.head k fixed, Exchange X.1 U.1 ∧
        Walk (fun u v : InputState D.tail D.head k fixed => Exchange u.1 v.1) n U T := by
    generalize he : n + 1 = m at h
    rcases h with ⟨walk, _⟩
    cases walk with
    | nil => omega
    | @cons a d x u t hmove rest =>
      obtain ⟨rfl, hx⟩ := hmove
      have eq : d = n := by omega
      exact ⟨u, hx, eq ▸ rest⟩
  obtain ⟨U, hU, route⟩ := findNext
  have minimal :
      Shortest (fun u v : InputState D.tail D.head k fixed => Exchange u.1 v.1) n U T := by
    refine ⟨route, ?_⟩
    intro j w
    have w' : Walk (fun u v : InputState D.tail D.head k fixed => Exchange u.1 v.1)
        (j + 1) X T := by
      simpa only [Nat.add_comm] using TokenSlidingDistances.Walk.cons ⟨rfl, hU⟩ w
    have hh := h.2 _ w'
    omega
  have ulen : D.shortestLength k fixed U.1 T.1 = some n := by
    have en := (D.shortestLength_eq_distance hk U T).trans (routeDistance_eq_natCast minimal)
    cases he : D.shortestLength k fixed U.1 T.1 with
    | none => simp only [he, asDistance, ENat.top_ne_natCast] at en
    | some p =>
      simp only [he, asDistance, ENat.natCast_inj] at en
      exact congrArg some en
  let ok W := D.splitAccept k fixed W && decide (D.shortestLength k fixed W T.1 = some n)
  have hUgood : ok U.1 = true := by
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq, ulen, and_true]
    exact (D.splitAccept_correct (D.fixed_root_in_source hk X) U.1).mpr U.2
  have hnext : (arcNeighbors X.1).find? ok ≠ none := by
    intro hnone
    exact List.find?_eq_none.mp hnone U.1 (mem_arcNeighbors.mpr hU) hUgood
  obtain ⟨W, hW⟩ := Option.ne_none_iff_exists'.mp hnext
  have wgood := List.find?_some hW
  have good : D.splitAccept k fixed W = true ∧ D.shortestLength k fixed W T.1 = some n := by
    simpa only [ok, Bool.and_eq_true, decide_eq_true_eq] using wgood
  let next : InputState D.tail D.head k fixed :=
    ⟨W, (D.splitAccept_correct (D.fixed_root_in_source hk X) W).mp good.1⟩
  have en : routeDistance (fun u v : InputState D.tail D.head k fixed => Exchange u.1 v.1)
      next T = (n : ℕ∞) := by
    rw [← D.shortestLength_eq_distance hk next T]
    exact congrArg asDistance good.2
  have short :
      Shortest (fun u v : InputState D.tail D.head k fixed => Exchange u.1 v.1) n next T := by
    classical
    by_cases hwalk : ∃ j,
      Walk (fun u v : InputState D.tail D.head k fixed => Exchange u.1 v.1) j next T
    · have hval : Nat.find hwalk = n := by
        simpa only [routeDistance, dif_pos hwalk, ENat.natCast_inj] using en
      rw [← hval]
      exact ⟨Nat.find_spec hwalk, fun _ hj => Nat.find_min' hwalk hj⟩
    · have hno := routeDistance_eq_top_iff.mpr hwalk
      rw [hno] at en
      exact (ENat.top_ne_natCast _ en).elim
  exact ⟨next, hW, mem_arcNeighbors.mp (List.mem_of_find?_eq_some hW), short⟩

/-- Expand exact lengths into a shortest sequence of feasible original selections. -/
def recoverShortest (k : ℕ) (fixed : Option V) (T : Finset A) :
    ℕ → Finset A → Option (List (Finset A)) :=
  Nat.rec (fun X => if X = T then some [X] else none) fun n rec X =>
    (D.nextOnShortest k fixed T X n).bind fun U =>
      (rec U).map (List.cons X)

theorem recoverShortest_succ (k : ℕ) (fixed : Option V) (T X : Finset A) (n : ℕ) :
    D.recoverShortest k fixed T (n + 1) X =
      (D.nextOnShortest k fixed T X n).bind (fun U =>
        (D.recoverShortest k fixed T n U).map (List.cons X)) := rfl

theorem recoverShortest_complete {k n : ℕ} {fixed : Option V} (hk : 0 < k)
    (X T : InputState D.tail D.head k fixed)
    (h : Shortest (fun u v : InputState D.tail D.head k fixed => Exchange u.1 v.1) n X T) :
    ∃ xs, D.recoverShortest k fixed T.1 n X.1 = some xs ∧
      SearchTrace arcExchangeBool X.1 T.1 n xs ∧
        ∀ Y ∈ xs, InputFeasible D.tail D.head k fixed Y := by
  induction n generalizing X with
  | zero =>
    have w := h.1
    have eq : X = T := by
      generalize hz : 0 = m at w
      cases w with
      | nil => rfl
      | cons e _ =>
        have ee := e.1
        omega
    subst X
    exact ⟨[T.1], by simp [recoverShortest], SearchTrace.stop _, fun Y hY => by
      obtain rfl := List.mem_singleton.mp hY
      exact T.2⟩
  | succ n ih =>
    obtain ⟨U, hu, hx, hn⟩ := D.nextOnShortest_complete hk X T h
    obtain ⟨us, his, ht, all⟩ := ih U hn
    refine ⟨X.1 :: us, ?_, ht.extend (arcExchangeBool_iff.mpr hx), ?_⟩
    · simp only [D.recoverShortest_succ, hu, Option.bind_some, his, Option.map_some]
    · intro Y hY
      rcases List.mem_cons.mp hY with rfl | hY
      · exact X.2
      · exact all Y hY

/-- Execute the global distance computation and lift exactly that many original swaps. -/
def shortestTrace (k : ℕ) (fixed : Option V) (S T : Finset A) : Option (List (Finset A)) :=
  (D.shortestLength k fixed S T).bind fun n => D.recoverShortest k fixed T n S

theorem shortestTrace_complete {k n : ℕ} {fixed : Option V} (hk : 0 < k)
    (X T : InputState D.tail D.head k fixed)
    (h : Shortest (fun u v : InputState D.tail D.head k fixed => Exchange u.1 v.1) n X T) :
    ∃ xs, D.shortestTrace k fixed X.1 T.1 = some xs ∧
      SearchTrace arcExchangeBool X.1 T.1 n xs ∧
        ∀ Y ∈ xs, InputFeasible D.tail D.head k fixed Y := by
  have el := (D.shortestLength_eq_distance hk X T).trans (routeDistance_eq_natCast h)
  have el' : D.shortestLength k fixed X.1 T.1 = some n := by
    cases he : D.shortestLength k fixed X.1 T.1 with
    | none => simp only [he, asDistance, ENat.top_ne_natCast] at el
    | some n' =>
      simp only [he, asDistance, ENat.natCast_inj] at el
      exact congrArg some el
  obtain ⟨xs, hxs, ht, ha⟩ := D.recoverShortest_complete hk X T h
  exact ⟨xs, by simp only [shortestTrace, el', Option.bind_some, hxs], ht, ha⟩

theorem shortestTrace_none_iff {k : ℕ} {fixed : Option V} (hk : 0 < k)
    (X T : InputState D.tail D.head k fixed) :
    D.shortestTrace k fixed X.1 T.1 = none ↔
      ¬ ∃ n, Walk (fun u v : InputState D.tail D.head k fixed => Exchange u.1 v.1) n X T := by
  classical
  constructor
  · intro e h
    have hs : Shortest (fun u v : InputState D.tail D.head k fixed => Exchange u.1 v.1)
        (Nat.find h) X T := ⟨Nat.find_spec h, fun _ hw => Nat.find_min' h hw⟩
    obtain ⟨xs, hxs, _, _⟩ := D.shortestTrace_complete hk X T hs
    rw [e] at hxs
    cases hxs
  · intro e
    have he := (D.shortestLength_eq_distance hk X T).trans (routeDistance_eq_top_iff.mpr e)
    cases e' : D.shortestLength k fixed X.1 T.1 with
    | none => simp only [shortestTrace, e', Option.bind_none]
    | some n =>
      simp only [e', asDistance] at he
      exact (ENat.top_ne_natCast n he.symm).elim

end Digraph

variable {V A : Type*} [LinearOrder V] [Fintype V] [Nonempty V] [LinearOrder A] [Fintype A]

/-- Global original-identifier route, with its SCCs computed from the arc endpoints. -/
def inputShortestTrace (tail head : A → V) (k : ℕ) (fixed : Option V) (S T : Finset A) :
    Option (List (Finset A)) :=
  (computeOrderedDigraph tail head).shortestTrace k fixed S T

theorem inputShortestTrace_complete (tail head : A → V) {k n : ℕ} {fixed : Option V} (hk : 0 < k)
    (X T : InputState tail head k fixed)
    (h : Shortest (fun u v : InputState tail head k fixed => Exchange u.1 v.1) n X T) :
    ∃ xs, inputShortestTrace tail head k fixed X.1 T.1 = some xs ∧
      SearchTrace arcExchangeBool X.1 T.1 n xs ∧
        ∀ Y ∈ xs, InputFeasible tail head k fixed Y :=
  (computeOrderedDigraph tail head).shortestTrace_complete hk X T h

theorem inputShortestTrace_none_iff (tail head : A → V) {k : ℕ} {fixed : Option V} (hk : 0 < k)
    (X T : InputState tail head k fixed) :
    inputShortestTrace tail head k fixed X.1 T.1 = none ↔
      ¬ ∃ n, Walk (fun u v : InputState tail head k fixed => Exchange u.1 v.1) n X T :=
  (computeOrderedDigraph tail head).shortestTrace_none_iff hk X T

end ArborescenceDistances
