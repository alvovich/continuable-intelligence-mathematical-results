import TwoMoveBipartite.Timing

/-! # Charge exactly the middle queries visited by the actual executable -/

namespace TwoMoveBipartite

variable {n : ℕ}

private def measuredChoice {X : Type*} (queries : List (ℕ × (Unit → Option X))) : ℕ × Option X :=
  List.rec (motive := fun _ => Unit → ℕ × Option X)
    (fun _ => (0, none))
    (fun query _ rec _ =>
      match query.2 () with
      | some x => (query.1, some x)
      | none =>
        let next := rec ()
        (query.1 + next.1, next.2)) queries ()

private theorem measuredChoice_result {X : Type*} (queries : List (ℕ × (Unit → Option X))) :
    (measuredChoice queries).2 = (queries.map Prod.snd).findSome? fun f => f () := by
  induction queries with
  | nil => rfl
  | cons q qs ih =>
    have eqn : measuredChoice (q :: qs) =
        (match q.2 () with
        | some x => (q.1, some x)
        | none => (q.1 + (measuredChoice qs).1, (measuredChoice qs).2)) := rfl
    rw [eqn, List.map_cons]
    cases h : q.2 () with
    | none =>
      rw [List.findSome?_cons_of_isNone (by simp [h])]
      exact ih
    | some x => rw [List.findSome?_cons_of_isSome (by simp [h]), h]

private theorem measuredChoice_budget {X : Type*} (queries : List (ℕ × (Unit → Option X))) :
    (measuredChoice queries).1 ≤ (queries.map Prod.fst).sum := by
  induction queries with
  | nil => exact le_rfl
  | cons q qs ih =>
    have eqn : measuredChoice (q :: qs) =
        (match q.2 () with
        | some x => (q.1, some x)
        | none => (q.1 + (measuredChoice qs).1, (measuredChoice qs).2)) := rfl
    rw [eqn, List.map_cons, List.sum_cons]
    split
    · exact Nat.le_add_right _ _
    · exact Nat.add_le_add_left ih _

private def upperCharge (g : ListedGraph n) (P Q : Mask n) : ℕ :=
  comparableCharge n g.entries +
    if P.subsetOf Q || Q.subsetOf P then 0
    else (P.union Q).opposite.selected.card * pruningCharge n g.entries

private theorem upperCharge_ceiling (g : ListedGraph n) (P Q : Mask n) :
    upperCharge g P Q ≤ comparableCharge n g.entries + n * pruningCharge n g.entries := by
  unfold upperCharge
  split
  · exact Nat.add_le_add_left (Nat.zero_le _) _
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (pruning_fuel_le _)) _

private theorem upperCharge_of_comparable (g : ListedGraph n) (P Q : Mask n)
    (h : (P.subsetOf Q || Q.subsetOf P) = true) :
    upperCharge g P Q = comparableCharge n g.entries := by
  simp only [upperCharge, h, ite_true, Nat.add_zero]

private theorem opposite_comparable {P Q : Mask n} (h : (P.subsetOf Q || Q.subsetOf P) = true) :
    (P.opposite.subsetOf Q.opposite || Q.opposite.subsetOf P.opposite) = true := by
  simp only [Bool.or_eq_true, Mask.subsetOf_correct, Mask.opposite_selected] at h ⊢
  exact h.elim (fun h => Or.inr (outside_antitone h)) (fun h => Or.inl (outside_antitone h))

private def measuredQueries (g : ListedGraph n) (R P Q : Mask n) :
    List (ℕ × (Unit → Option (Mask n))) :=
  [(intervalCharge n g.entries, fun _ => intervalWitness g R P Q),
   (intervalCharge n g.entries, fun _ => intervalWitness g R Q P),
   (upperCharge g P Q, fun _ => upperWitness g R P Q),
   (upperCharge g P.opposite Q.opposite,
    fun _ => (upperWitness g R.opposite P.opposite Q.opposite).map Mask.opposite)]

/-- An instrumented run returns the same original route and charges the actual visited queries. -/
def measuredRoute (g : ListedGraph n) (R I J : Mask n) : ℕ × Option (ShortRoute n) :=
  if I.same J then (2 * n, some .zero)
  else if (I.flipped J).connected g then (4 * n + traversalCharge n g.entries, some .one)
  else
    let work := measuredChoice (measuredQueries g R (I.flipped R) (J.flipped R))
    (10 * n + traversalCharge n g.entries + work.1,
      work.2.map fun Z => .two (Z.flipped R))

theorem measuredRoute_result (g : ListedGraph n) (R I J : Mask n) :
    (measuredRoute g R I J).2 = listedShortestAtMostTwo g R I J := by
  unfold measuredRoute listedShortestAtMostTwo
  split
  · rfl
  · split
    · rfl
    · dsimp only []
      rw [measuredChoice_result]
      rfl

private theorem measure_middle_bound (g : ListedGraph n) (R P Q : Mask n) :
    (measuredChoice (measuredQueries g R P Q)).1 ≤
      2 * intervalCharge n g.entries + 2 * comparableCharge n g.entries +
        if P.subsetOf Q || Q.subsetOf P then 0 else 2 * n * pruningCharge n g.entries := by
  apply (measuredChoice_budget _).trans
  simp only [measuredQueries, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  by_cases h : (P.subsetOf Q || Q.subsetOf P) = true
  · rw [upperCharge_of_comparable g P Q h,
      upperCharge_of_comparable g P.opposite Q.opposite (opposite_comparable h), if_pos h]
    omega
  · rw [if_neg h]
    have up := upperCharge_ceiling g P Q
    have down := upperCharge_ceiling g P.opposite Q.opposite
    rw [show 2 * n * pruningCharge n g.entries =
      n * pruningCharge n g.entries + n * pruningCharge n g.entries by ring]
    omega

/-- The charged actual run is bounded by the explicit-list envelope. -/
theorem measuredRoute_budget (g : ListedGraph n) (R I J : Mask n) :
    (measuredRoute g R I J).1 ≤ routeScanCharge n g.entries (comparableInputs R I J) := by
  unfold measuredRoute
  split
  · unfold routeScanCharge
    omega
  · split
    · unfold routeScanCharge
      omega
    · have h := measure_middle_bound g R (I.flipped R) (J.flipped R)
      unfold routeScanCharge comparableInputs
      dsimp only []
      omega

theorem measuredRoute_comparable (g : ListedGraph n) (R I J : Mask n)
    (h : comparableInputs R I J = true) :
    (measuredRoute g R I J).1 ≤ 256 * (n + g.toSimpleGraph.edgeFinset.card) :=
  (measuredRoute_budget g R I J).trans (route_comparable_scan_bound g R I J h)

theorem measuredRoute_general (g : ListedGraph n) (R I J : Mask n) (positive : 0 < n) :
    (measuredRoute g R I J).1 ≤ 256 * (n * (n + g.toSimpleGraph.edgeFinset.card)) :=
  (measuredRoute_budget g R I J).trans (route_general_scan_bound g R I J positive)

end TwoMoveBipartite
