import ArborescenceDistances.SearchCost

/-! # End-to-end finite search envelope in the maximum actual component size -/

namespace ArborescenceDistances

open Finset

/-- A uniform upper bound on the number of tested profiles of any component. -/
def componentProfileBound (k s : ℕ) : ℕ := (k + 1) ^ (4 * s * (s + 1))

/-- The actual backwards-layer predicate scans per factor query. -/
def queryProbeBound (Q : ℕ) : ℕ := (Q + 1) * (Q * (Q * Q) + 1)

theorem queryProbeBound_mono : Monotone queryProbeBound := by
  intro q Q h
  exact Nat.mul_le_mul (Nat.succ_le_succ h)
    (Nat.succ_le_succ (Nat.mul_le_mul h (Nat.mul_le_mul h h)))

namespace Digraph
variable {V A : Type*} {b : ℕ} (D : Digraph V A b)
variable [LinearOrder V] [Fintype V] [LinearOrder A] [Fintype A]

omit [LinearOrder A] [Fintype A] in
theorem localProfile_budget (c : Fin (b + 1)) (k s : ℕ)
    (h : Fintype.card {v // D.block v = c} ≤ s) :
    Fintype.card (D.Profile c k) ≤ componentProfileBound k s := by
  rw [D.profile_card]
  exact Nat.pow_le_pow_right (Nat.le_add_left 1 k)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 h) (Nat.succ_le_succ h))

/-- Instrument the exact calls made by one global distance query. -/
def measuredGlobalLength (k : ℕ) (fixed : Option V) (S T : Finset A) : ℕ × Option ℕ :=
  let calls := (List.finRange (b + 1)).map fun c =>
    let sc := D.restrict S c
    let tc := D.restrict T c
    measuredFirstReach (D.profileEdge D.sourceBase c fixed sc tc)
      (D.profileOf c k sc tc sc) (D.profileOf c k sc tc tc)
  ((calls.map Prod.fst).sum, totalLengths (calls.map Prod.snd))

theorem measuredGlobalLength_result (k : ℕ) (fixed : Option V) (S T : Finset A) :
    (D.measuredGlobalLength k fixed S T).2 = D.shortestLength k fixed S T := by
  simp only [measuredGlobalLength, shortestLength, List.map_map, localShortestLength]
  congr 1
  exact List.map_congr_left (fun _ _ => measuredFirstReach_result _ _ _)

theorem measuredGlobalLength_budget (k s : ℕ) (fixed : Option V) (S T : Finset A)
    (small : ∀ c, Fintype.card {v // D.block v = c} ≤ s) :
    (D.measuredGlobalLength k fixed S T).1 ≤
      Fintype.card V * queryProbeBound (componentProfileBound k s) := by
  unfold measuredGlobalLength
  dsimp only []
  rw [List.map_map]
  let Q := queryProbeBound (componentProfileBound k s)
  let f (c : Fin (b + 1)) :=
    let sc := D.restrict S c
    let tc := D.restrict T c
    (measuredFirstReach (D.profileEdge D.sourceBase c fixed sc tc)
      (D.profileOf c k sc tc sc) (D.profileOf c k sc tc tc)).1
  change ((List.finRange (b + 1)).map f).sum ≤ _
  have h := List.sum_le_sum
    (l := List.finRange (b + 1)) (f := f) (g := fun _ => Q) (fun c _ =>
      (measuredFirstReach_budget _ _ _).trans
        (queryProbeBound_mono (D.localProfile_budget c k s (small c))))
  have hsum : ((List.finRange (b + 1)).map (fun _ => Q)).sum = (b + 1) * Q := by
    rw [List.map_const', List.sum_replicate, List.length_finRange, nsmul_eq_mul]
    rfl
  rw [hsum] at h
  have hV : b + 1 ≤ Fintype.card V := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective D.block D.nonemptyBlock
  exact h.trans (Nat.mul_le_mul_right _ hV)

omit [Fintype A] in
theorem shortest_fuel_budget [Finite A] {k n s : ℕ} {fixed : Option V} (hk : 0 < k)
    (small : ∀ c, Fintype.card {v // D.block v = c} ≤ s)
    (S T : InputState D.tail D.head k fixed)
    (h : Shortest (fun u v : InputState D.tail D.head k fixed => Exchange u.1 v.1) n S T) :
    n ≤ Fintype.card V * componentProfileBound k s := by
  have bb := D.shortest_fuel_le_profile_sum hk S T h
  have hp : (∑ c : Fin (b + 1), Fintype.card (D.Profile c k)) ≤
      ∑ _c : Fin (b + 1), componentProfileBound k s :=
    sum_le_sum fun c _ => D.localProfile_budget c k s (small c)
  have hV : b + 1 ≤ Fintype.card V := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective D.block D.nonemptyBlock
  have hh := bb.trans hp
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  exact hh.trans (Nat.mul_le_mul_right _ hV)

/-- Charge the initial query and every visited recovery proposal at the maximum
per-query cost. Every recovery proposal calls the exact distance at most once. -/
def chargedBreadthProbes (k s : ℕ) (fixed : Option V) (S T : Finset A) : ℕ :=
  let u := D.measuredGlobalLength k fixed S T
  match u.2 with
  | none => u.1
  | some n => u.1 + (D.measuredRecover k fixed T n S).1 *
      (Fintype.card V * queryProbeBound (componentProfileBound k s))

theorem chargedBreadthProbes_budget {k s : ℕ} {fixed : Option V} (hk : 0 < k)
    (small : ∀ c, Fintype.card {v // D.block v = c} ≤ s)
    (S T : InputState D.tail D.head k fixed) :
    D.chargedBreadthProbes k s fixed S.1 T.1 ≤
      (1 + Fintype.card V * componentProfileBound k s * Fintype.card A ^ 2) *
        (Fintype.card V * queryProbeBound (componentProfileBound k s)) := by
  unfold chargedBreadthProbes
  dsimp only []
  let Q := Fintype.card V * queryProbeBound (componentProfileBound k s)
  have query := D.measuredGlobalLength_budget k s fixed S.1 T.1 small
  cases h : (D.measuredGlobalLength k fixed S.1 T.1).2 with
  | none =>
    exact query.trans (by rw [Nat.add_mul, one_mul]; exact Nat.le_add_right _ _)
  | some n =>
    have distance : routeDistance (fun u v : InputState D.tail D.head k fixed => Exchange u.1 v.1)
        S T = (n : ℕ∞) := by
      rw [← D.shortestLength_eq_distance hk S T, ← D.measuredGlobalLength_result, h]
      rfl
    classical
    have anyRoute : ∃ j, Walk
        (fun u v : InputState D.tail D.head k fixed => Exchange u.1 v.1) j S T := by
      by_contra hh
      rw [routeDistance_eq_top_iff.mpr hh] at distance
      exact ENat.top_ne_natCast n distance
    have hn : Nat.find anyRoute = n := by
      simpa only [routeDistance, dif_pos anyRoute, ENat.natCast_inj] using distance
    have sh : Shortest (fun u v : InputState D.tail D.head k fixed => Exchange u.1 v.1)
        n S T := hn ▸ ⟨Nat.find_spec anyRoute, fun _ h => Nat.find_min' anyRoute h⟩
    have nbound := D.shortest_fuel_budget hk small S T sh
    have recovery := (D.measuredRecover_budget k fixed T.1 S.1 n).trans
      (Nat.mul_le_mul_right _ nbound)
    have cost := Nat.add_le_add query (Nat.mul_le_mul_right Q recovery)
    rw [Nat.add_mul, one_mul]
    exact cost

end Digraph
end ArborescenceDistances
