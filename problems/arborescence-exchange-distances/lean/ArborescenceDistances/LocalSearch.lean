import ArborescenceDistances.Profiles
import ArborescenceDistances.BreadthTrace

/-! # Exact executable search in an actual arborescence-packing factor -/

namespace ArborescenceDistances

open Finset

namespace Digraph
variable {V A : Type*} {b : ℕ} (D : Digraph V A b)
variable [LinearOrder V] [Fintype V] [LinearOrder A] [Fintype A]

/-- The larger coordinates used in the original orbit quotient, zero off the factor. -/
def expandProfile (c : Fin (b + 1)) {k : ℕ} (q : D.Profile c k) :
    Option V × V × Bool × Bool → ℕ :=
  fun p => ∑ i : D.BlockClass c, if D.keyProjection c i = p then (q i).val else 0

omit [LinearOrder A] [Fintype A] in
private theorem expandProfile_at (c : Fin (b + 1)) {k : ℕ} (q : D.Profile c k)
    (i : D.BlockClass c) : D.expandProfile c q (D.keyProjection c i) = (q i).val := by
  unfold expandProfile
  rw [sum_eq_single i]
  · rw [if_pos rfl]
  · intro j _ h
    exact if_neg (fun he => h (D.keyProjection_injective c he))
  · simp

omit [Fintype A] in
theorem expandProfile_of_selection [Finite A] {c : Fin (b + 1)} {k : ℕ} {fixed : Option V}
    (S T X : D.LocalState k fixed c) :
    D.expandProfile c (D.profileOf c k S.1 T.1 X.1) = D.localCounts S T X := by
  funext p
  by_cases hp : p ∈ Set.range (D.keyProjection c)
  · obtain ⟨i, rfl⟩ := hp
    rw [D.expandProfile_at, D.profileOf_val]
  · rw [D.count_zero_off_class S T X p hp]
    apply sum_eq_zero
    intro i _
    exact if_neg fun h => hp ⟨i, h⟩

/-- An actual quotient edge tests two feasible profiles and one unit transfer. -/
def profileEdge (base : D.SourceVertex) (c : Fin (b + 1)) {k : ℕ} (fixed : Option V)
    (S T : Finset A) (q r : D.Profile c k) : Bool :=
  D.profileAccept base c fixed S T q && D.profileAccept base c fixed S T r &&
    decide (∃ d r', d ≠ r' ∧ ∀ i, D.expandProfile c r i + (if i = d then 1 else 0) =
      D.expandProfile c q i + (if i = r' then 1 else 0))

private theorem edge_of_localCounts {c : Fin (b + 1)} {k : ℕ} {fixed : Option V}
    (base : D.SourceVertex) (fixed_in : ∀ v, fixed = some v → D.block v = 0)
    (S T X Y : D.LocalState k fixed c)
    (hw : QuotEdge (fun u v : D.LocalState k fixed c => Exchange u.1 v.1)
      (D.localCounts S T) (D.localCounts S T X) (D.localCounts S T Y)) :
    D.profileEdge base c fixed S.1 T.1 (D.profileOf c k S.1 T.1 X.1)
      (D.profileOf c k S.1 T.1 Y.1) = true := by
  simp only [profileEdge, Bool.and_eq_true, decide_eq_true_eq, D.profileOf_accept base fixed_in,
    D.expandProfile_of_selection, true_and]
  exact (D.local_quotientEdge_iff_transfer S T X Y).mp hw

theorem localCounts_of_profileEdge {c : Fin (b + 1)} {k : ℕ} {fixed : Option V}
    (base : D.SourceVertex) (fixed_in : ∀ v, fixed = some v → D.block v = 0)
    (S T : D.LocalState k fixed c) {q r : D.Profile c k}
    (h : D.profileEdge base c fixed S.1 T.1 q r = true) :
    QuotEdge (fun u v : D.LocalState k fixed c => Exchange u.1 v.1) (D.localCounts S T)
      (D.expandProfile c q) (D.expandProfile c r) := by
  simp only [profileEdge, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hq, hr⟩, hmove⟩ := h
  obtain ⟨qf, qr⟩ := D.profileAccept_contents base fixed_in S.1 T.1 q hq
  obtain ⟨rf, rr⟩ := D.profileAccept_contents base fixed_in S.1 T.1 r hr
  let X : D.LocalState k fixed c := ⟨_, qf⟩
  let Y : D.LocalState k fixed c := ⟨_, rf⟩
  have eq_q : D.expandProfile c q = D.localCounts S T X := by
    rw [← qr]
    exact D.expandProfile_of_selection S T X
  have eq_r : D.expandProfile c r = D.localCounts S T Y := by
    rw [← rr]
    exact D.expandProfile_of_selection S T Y
  rw [eq_q, eq_r] at hmove ⊢
  exact (D.local_quotientEdge_iff_transfer S T X Y).mpr hmove

private theorem profileWalk_of_rawWalk {c : Fin (b + 1)} {k : ℕ} {fixed : Option V}
    (base : D.SourceVertex) (fixed_in : ∀ v, fixed = some v → D.block v = 0)
    (S T X Y : D.LocalState k fixed c) {n : ℕ}
    (hw : Walk (QuotEdge (fun u v : D.LocalState k fixed c => Exchange u.1 v.1)
      (D.localCounts S T)) n (D.localCounts S T X) (D.localCounts S T Y)) :
    Walk (fun q r => D.profileEdge base c fixed S.1 T.1 q r = true) n
      (D.profileOf c k S.1 T.1 X.1) (D.profileOf c k S.1 T.1 Y.1) := by
  let edge := QuotEdge (fun u v : D.LocalState k fixed c => Exchange u.1 v.1) (D.localCounts S T)
  let e := fun (q r : D.Profile c k) => D.profileEdge base c fixed S.1 T.1 q r = true
  let p := fun X : D.LocalState k fixed c => D.profileOf c k S.1 T.1 X.1
  have lift {m : ℕ} {q r} (w : Walk edge m q r) :
      ∀ U W : D.LocalState k fixed c, D.localCounts S T U = q → D.localCounts S T W = r →
        Walk e m (p U) (p W) := by
    induction w with
    | nil v =>
      intro U W hu hw
      have ep : p U = p W := (D.profileOf_eq_iff S T U W).mpr (hu.trans hw.symm)
      rw [ep]
      exact Walk.refl _
    | @cons a j q r s step _ ih =>
      intro U W hu hw
      obtain ⟨rfl, hs⟩ := step
      obtain ⟨hne, P, Q, hp, hq, move⟩ := hs
      apply TokenSlidingDistances.Walk.cons (y := p Q) _ (ih Q W hq hw)
      refine ⟨rfl, D.edge_of_localCounts base fixed_in S T U Q ?_⟩
      rw [hu, hq]
      exact ⟨hne, P, Q, hp, hq, move⟩
  exact lift hw X Y rfl rfl

theorem local_profile_within_iff {c : Fin (b + 1)} {k : ℕ} {fixed : Option V}
    {n : ℕ} (base : D.SourceVertex) (fixed_in : ∀ v, fixed = some v → D.block v = 0)
    (S T : D.LocalState k fixed c) :
    Within (fun u v : D.LocalState k fixed c => Exchange u.1 v.1) n S T ↔
      Within (fun q r => D.profileEdge base c fixed S.1 T.1 q r = true) n
        (D.profileOf c k S.1 T.1 S.1) (D.profileOf c k S.1 T.1 T.1) := by
  rw [D.local_quotient_within_iff S T]
  constructor
  · rintro ⟨m, hm, hw⟩
    exact ⟨m, hm, D.profileWalk_of_rawWalk base fixed_in S T S T hw⟩
  · rintro ⟨m, hm, hw⟩
    refine ⟨m, hm, ?_⟩
    have mapped := hw.map (D.expandProfile c) (D.localCounts_of_profileEdge base fixed_in S T)
    simpa only [D.expandProfile_of_selection] using mapped

/-- Search the finite profiles of the supplied local factor. -/
def localShortestLength (base : D.SourceVertex) (c : Fin (b + 1)) (k : ℕ) (fixed : Option V)
    (S T : Finset A) : Option ℕ :=
  firstReach (D.profileEdge base c fixed S T) (D.profileOf c k S T S) (D.profileOf c k S T T)

theorem localShortestLength_eq_some {c : Fin (b + 1)} {k : ℕ} {fixed : Option V} {n : ℕ}
    (base : D.SourceVertex) (fixed_in : ∀ v, fixed = some v → D.block v = 0)
    (S T : D.LocalState k fixed c) :
    D.localShortestLength base c k fixed S.1 T.1 = some n ↔
      Shortest (fun u v : D.LocalState k fixed c => Exchange u.1 v.1) n S T := by
  rw [localShortestLength, firstReach_eq_some]
  constructor
  · intro hs
    obtain ⟨m, hm, hw⟩ := (D.local_profile_within_iff base fixed_in S T).mpr ⟨n, le_rfl, hs.1⟩
    have least (i : ℕ) (wi : Walk (fun u v : D.LocalState k fixed c => Exchange u.1 v.1) i S T) :
        n ≤ i := by
      obtain ⟨j, hj, wj⟩ := (D.local_profile_within_iff base fixed_in S T).mp ⟨i, le_rfl, wi⟩
      exact (hs.2 j wj).trans hj
    obtain rfl := le_antisymm hm (least m hw)
    exact ⟨hw, least⟩
  · intro hs
    obtain ⟨m, hm, hw⟩ := (D.local_profile_within_iff base fixed_in S T).mp ⟨n, le_rfl, hs.1⟩
    have least (i : ℕ) (wi : Walk (fun q r => D.profileEdge base c fixed S.1 T.1 q r = true) i
        (D.profileOf c k S.1 T.1 S.1) (D.profileOf c k S.1 T.1 T.1)) : n ≤ i := by
      obtain ⟨j, hj, wj⟩ := (D.local_profile_within_iff base fixed_in S T).mpr ⟨i, le_rfl, wi⟩
      exact (hs.2 j wj).trans hj
    obtain rfl := le_antisymm hm (least m hw)
    exact ⟨hw, least⟩

theorem localShortestLength_eq_distance {c : Fin (b + 1)} {k : ℕ} {fixed : Option V}
    (base : D.SourceVertex) (fixed_in : ∀ v, fixed = some v → D.block v = 0)
    (S T : D.LocalState k fixed c) :
    (match D.localShortestLength base c k fixed S.1 T.1 with
      | none => ⊤
      | some n => (n : ℕ∞)) =
        routeDistance (fun u v : D.LocalState k fixed c => Exchange u.1 v.1) S T := by
  cases h : D.localShortestLength base c k fixed S.1 T.1 with
  | some n =>
    exact (routeDistance_eq_natCast ((D.localShortestLength_eq_some base fixed_in S T).mp h)).symm
  | none =>
    apply Eq.symm
    apply routeDistance_eq_top_iff.mpr
    rintro ⟨n, hw⟩
    obtain ⟨m, _, hp⟩ := (D.local_profile_within_iff base fixed_in S T).mp ⟨n, le_rfl, hw⟩
    exact (firstReach_eq_none.mp h) ⟨m, hp⟩

end Digraph
end ArborescenceDistances
