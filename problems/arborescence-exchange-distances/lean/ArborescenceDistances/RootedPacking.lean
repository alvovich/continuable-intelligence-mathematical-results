import ArborescenceDistances.CutGrowth

/-! # An exact rooted packing criterion on the selected arc identifiers -/

namespace ArborescenceDistances

open Finset Relation

variable {A V : Type*} [DecidableEq V] [DecidableEq A]
variable (tail head : A → V)

/-- The selected set has at least `k` entering identifiers at each nonempty cut
avoiding the prescribed root. -/
def RootedCuts (S : Finset A) (root : V) (k : ℕ) : Prop :=
  ∀ X : Finset V, X.Nonempty → root ∉ X → k ≤ (enteringArcs tail head S X).card

/-- The selected set has exactly the indegrees of `k` trees from the given root. -/
def RootedDegree (S : Finset A) (root : V) (k : ℕ) : Prop :=
  ∀ v, headCard head S v = if v = root then 0 else k

omit [DecidableEq A] in
/-- A partial rooted tree has reached precisely a recorded set of vertices. -/
structure PartialRootTree (S : Finset A) (root : V) (T : Finset V) : Prop where
  root_mem : root ∈ T
  indegree : ∀ v, headCard head S v = if v ∈ T ∧ v ≠ root then 1 else 0
  reaches : ∀ v ∈ T, ReflTransGen (fun x y => ∃ a ∈ S, tail a = x ∧ head a = y) root v

private theorem headCard_insert {S : Finset A} {a : A} (ha : a ∉ S) (v : V) :
    headCard head (insert a S) v = headCard head S v + if head a = v then 1 else 0 := by
  unfold headCard
  by_cases hv : head a = v
  · rw [filter_insert, if_pos hv, card_insert_of_notMem (fun h => ha (mem_filter.mp h).1)]
    simp only [if_pos hv]
  · simp only [filter_insert, if_neg hv, Nat.add_zero]

private theorem partialRootTree_insert {S : Finset A} {root : V} {T : Finset V} {a : A}
    (p : PartialRootTree tail head S root T) (ha : a ∉ S) (ht : tail a ∈ T) (hh : head a ∉ T) :
    PartialRootTree tail head (insert a S) root (insert (head a) T) := by
  refine ⟨mem_insert_of_mem p.root_mem, ?_, ?_⟩
  · intro v
    rw [headCard_insert head ha, p.indegree]
    by_cases hv : head a = v
    · obtain rfl := hv
      have hroot : head a ≠ root := fun h => hh (h.symm ▸ p.root_mem)
      simp [hh, hroot]
    · simp [hv, Ne.symm hv]
  · intro v hv
    have keep (w : V) (hw : w ∈ T) :
        ReflTransGen (fun x y => ∃ b ∈ insert a S, tail b = x ∧ head b = y) root w :=
      ReflTransGen.mono (by
        rintro _ _ ⟨b, hb, ht', hh'⟩
        exact ⟨b, mem_insert_of_mem hb, ht', hh'⟩) _ _ (p.reaches w hw)
    rcases mem_insert.mp hv with rfl | hv
    · exact (keep (tail a) ht).tail ⟨a, mem_insert_self _ _, rfl, rfl⟩
    · exact keep _ hv

omit [DecidableEq A] in
private theorem partialRootTree_empty (root : V) :
    PartialRootTree tail head (∅ : Finset A) root {root} := by
  refine ⟨mem_singleton_self _, ?_, ?_⟩
  · intro v
    simp [headCard]
  · intro v hv
    obtain rfl := mem_singleton.mp hv
    exact .refl

/-- The residual cut invariant constructs one spanning tree while preserving
the smaller packing demand on its arc complement. -/
private theorem finish_root_tree [Finite V] {P S : Finset A} {root : V}
    {T : Finset V} {k : ℕ} (hsub : S ⊆ P) (hT : PartialRootTree tail head S root T)
    (hc : GrowthCuts tail head (P \ S) root T k) :
    ∃ U ⊆ P, InputTree tail head U root ∧ RootedCuts tail head (P \ U) root k := by
  let : Fintype V := Fintype.ofFinite V
  have run (n : ℕ) (S : Finset A) (T : Finset V) (hn : T.card + n = Fintype.card V)
      (hS : S ⊆ P) (hT' : PartialRootTree tail head S root T)
      (hcut : GrowthCuts tail head (P \ S) root T k) :
      ∃ U ⊆ P, InputTree tail head U root ∧ RootedCuts tail head (P \ U) root k := by
    induction n using Nat.strong_induction_on generalizing S T with
    | h n ih =>
      by_cases hfull : T = univ
      · subst T
        refine ⟨S, hS, ⟨?_, fun v => hT'.reaches v (mem_univ _)⟩, ?_⟩
        · intro v
          change headCard head S v = _
          rw [hT'.indegree]
          by_cases hv : v = root <;> simp [hv]
        · intro X hx hroot
          have h := hcut X hx hroot
          omega
      have hpos : 0 < n := by
        have hlt : T.card < (univ : Finset V).card :=
          card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hfull⟩)
        rw [card_univ] at hlt
        omega
      obtain ⟨a, ha, ht, hh, hblock⟩ :=
        exists_unblocked_growth tail head hcut hT'.root_mem hfull
      have hm := mem_sdiff.mp ha
      have hsub' : insert a S ⊆ P := insert_subset hm.1 hS
      have ht' := partialRootTree_insert tail head hT' hm.2 ht hh
      have hcuts := growthCuts_erase_insert tail head hcut hblock
      have hres : (P \ S).erase a = P \ insert a S := by
        ext x
        simp only [mem_erase, mem_sdiff, mem_insert]
        tauto
      rw [hres] at hcuts
      have hcard : (insert (head a) T).card + (n - 1) = Fintype.card V := by
        rw [card_insert_of_notMem hh]
        omega
      exact ih (n - 1) (by omega) _ _ hcard hsub' ht' hcuts
  have hcard := card_le_univ T
  exact run (Fintype.card V - T.card) S T (by omega) hsub hT hc

private theorem headCard_split {S U : Finset A} (hU : U ⊆ S) (v : V) :
    headCard head (S \ U) v + headCard head U v = headCard head S v := by
  let a := S.filter fun e => head e = v
  let b := U.filter fun e => head e = v
  have hs : b ⊆ a := filter_subset_filter _ hU
  have hf : (S \ U).filter (fun e => head e = v) = a \ b := by
    ext e
    simp only [a, b, mem_sdiff, mem_filter]
    tauto
  unfold headCard
  rw [hf]
  exact card_sdiff_add_card_eq_card hs

private theorem partition_cons {S U : Finset A} {k : ℕ}
    (hU : U ⊆ S) (pieces : Fin k → Finset A) (part : Partition (S \ U) pieces) :
    Partition S (Fin.cases U pieces) := by
  refine ⟨?_, ?_⟩
  · intro a
    constructor
    · intro ha
      by_cases hu : a ∈ U
      · exact ⟨0, hu⟩
      · obtain ⟨i, hi⟩ := (part.covers _).mp (mem_sdiff.mpr ⟨ha, hu⟩)
        exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩
      cases i using Fin.cases with
      | zero => exact hU hi
      | succ i => exact (mem_sdiff.mp ((part.covers _).mpr ⟨i, hi⟩)).1
  · intro a i j hi hj
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact ((mem_sdiff.mp ((part.covers _).mpr ⟨j, hj⟩)).2 hi).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact ((mem_sdiff.mp ((part.covers _).mpr ⟨i, hi⟩)).2 hj).elim
      | succ j => exact congrArg Fin.succ (part.unique hi hj)

omit [DecidableEq A] in
/-- The rooted cut and exact indegree constraints suffice on the original graph. -/
theorem inputFeasible_fixed_of_cuts [Finite V] {S : Finset A} {root : V} {k : ℕ}
    (hdegree : RootedDegree head S root k) (hcuts : RootedCuts tail head S root k) :
    InputFeasible tail head k (some root) S := by
  classical
  induction k generalizing S with
  | zero =>
    have hS : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      have hd := hdegree (head a)
      have hz : headCard head S (head a) = 0 := by simpa using hd
      have hpos := card_pos.mpr (show (S.filter fun b => head b = head a).Nonempty from
        ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩)
      exact Nat.ne_of_gt hpos hz
    subst S
    refine ⟨Fin.elim0, ⟨fun _ => by simp, fun {_ i _} => Fin.elim0 i⟩, ?_⟩
    intro i
    exact i.elim0
  | succ k ih =>
    have hc : GrowthCuts tail head (S \ ∅) root {root} k := by
      intro X hx hr
      have hD : Disjoint X {root} := by simpa using hr
      simpa only [sdiff_empty, if_pos hD, Nat.succ_eq_add_one] using hcuts X hx hr
    obtain ⟨U, hU, hTree, hRest⟩ :=
      finish_root_tree tail head (empty_subset _) (partialRootTree_empty tail head root) hc
    have hd' : RootedDegree head (S \ U) root k := by
      intro v
      have hs := headCard_split head hU v
      have h0 : headCard head S v = if v = root then 0 else k + 1 := hdegree v
      have h1 : headCard head U v = if v = root then 0 else 1 := hTree.1 v
      change headCard head (S \ U) v = if v = root then 0 else k
      by_cases hv : v = root
      · subst v
        simp only [ite_true] at h0 h1 ⊢
        omega
      · simp only [if_neg hv] at h0 h1 ⊢
        omega
    obtain ⟨pieces, part, trees⟩ := ih hd' hRest
    refine ⟨Fin.cases U pieces, partition_cons hU pieces part, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨root, fun _ hv => Option.some.inj hv, hTree⟩
    | succ j => exact trees j

omit [DecidableEq A] in
private theorem inputTree_enters {S : Finset A} {root : V} (tree : InputTree tail head S root)
    {X : Finset V} (hx : X.Nonempty) (hr : root ∉ X) :
    (enteringArcs tail head S X).Nonempty := by
  obtain ⟨v, hv⟩ := hx
  have usePath (w : V) (h : ReflTransGen (fun x y => ∃ a ∈ S, tail a = x ∧ head a = y) root w) :
      w ∈ X → (enteringArcs tail head S X).Nonempty := by
    induction h with
    | refl => exact fun h => (hr h).elim
    | @tail u w p edge ih =>
      intro hw
      by_cases hu : u ∈ X
      · exact ih hu
      obtain ⟨a, ha, hta, hha⟩ := edge
      exact ⟨a, (mem_enteringArcs tail head).mpr ⟨ha, hha.symm ▸ hw, hta.symm ▸ hu⟩⟩
  exact usePath _ (tree.2 v) hv

omit [DecidableEq A] in
/-- An actual fixed-root packing implies the exact degree counts and every rooted cut. -/
theorem inputFeasible_fixed_constraints {S : Finset A} {root : V} {k : ℕ}
    (h : InputFeasible tail head k (some root) S) :
    RootedDegree head S root k ∧ RootedCuts tail head S root k := by
  obtain ⟨pieces, part, trees⟩ := h
  have ht (i : Fin k) : InputTree tail head (pieces i) root := by
    obtain ⟨r, hr, hp⟩ := trees i
    rwa [hr _ rfl] at hp
  refine ⟨?_, ?_⟩
  · intro v
    have p : Partition (S.filter fun a => head a = v)
        (fun i => (pieces i).filter fun a => head a = v) := by
      constructor
      · intro a
        simp only [mem_filter, part.covers]
        aesop
      · intro a i j hi hj
        exact part.unique (mem_filter.mp hi).1 (mem_filter.mp hj).1
    unfold headCard
    rw [p.card]
    simp only [(ht _).1]
    split <;> simp
  · intro X hx hr
    have p : Partition (enteringArcs tail head S X)
        (fun i => enteringArcs tail head (pieces i) X) := by
      constructor
      · intro a
        simp only [mem_enteringArcs, part.covers]
        aesop
      · intro a i j hi hj
        exact part.unique ((mem_enteringArcs tail head).mp hi).1
          ((mem_enteringArcs tail head).mp hj).1
    rw [p.card]
    have hd : (∑ _i : Fin k, (1 : ℕ)) ≤ ∑ i, (enteringArcs tail head (pieces i) X).card :=
      sum_le_sum fun i _ => card_pos.mpr (inputTree_enters tail head (ht i) hx hr)
    simpa using hd

omit [DecidableEq A] in
theorem inputFeasible_fixed_iff_constraints [Finite V] {S : Finset A} {root : V} {k : ℕ} :
    InputFeasible tail head k (some root) S ↔
      RootedDegree head S root k ∧ RootedCuts tail head S root k := by
  exact ⟨inputFeasible_fixed_constraints tail head,
    fun h => inputFeasible_fixed_of_cuts tail head h.1 h.2⟩

end ArborescenceDistances
