import ResidualFlow.FlowCutTest

/-! # Decomposition of unit flows into actual arc-identifier paths -/

open Finset

namespace ResidualFlow

variable {A V : Type*} [DecidableEq A] [DecidableEq V]
variable (tail head : A → V)

/-- A directed path retaining the original arc identifiers and its visited vertices. -/
inductive FlowTrail (U : Finset A) : V → V → List V → Finset A → Prop
  | stop (x : V) : FlowTrail U x x [x] ∅
  | prepend {a : A} {t : V} {xs : List V} {P : Finset A} :
      a ∈ U → tail a ∉ xs → a ∉ P → FlowTrail U (head a) t xs P →
      FlowTrail U (tail a) t (tail a :: xs) (insert a P)

namespace FlowTrail

variable {tail head}
variable {U S : Finset A} {p q : V} {xs : List V} {P : Finset A}

omit [DecidableEq V] in
theorem starts (h : FlowTrail tail head U p q xs P) : p ∈ xs := by
  cases h <;> simp

omit [DecidableEq V] in
theorem vertices (h : FlowTrail tail head U p q xs P) {a : A} (ha : a ∈ P) :
    tail a ∈ xs ∧ head a ∈ xs := by
  induction h with
  | stop _ => simp at ha
  | @prepend a' _ rest _ _ _ _ trail ih =>
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ trail.starts⟩
    · exact (ih ha).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

omit [DecidableEq V] in
theorem restrict (h : FlowTrail tail head U p q xs P) (he : U ⊆ S) :
    FlowTrail tail head S p q xs P := by
  induction h with
  | stop x => exact .stop x
  | prepend ha hn hf _ ih => exact .prepend (he ha) hn hf ih

omit [DecidableEq V] in
theorem subset (h : FlowTrail tail head U p q xs P) : P ⊆ U := by
  induction h with
  | stop _ => exact empty_subset _
  | prepend ha _ _ _ ih => exact insert_subset ha ih

theorem balance_remove (h : FlowTrail tail head U p q xs P) (X : Finset V) :
    cutBalance tail head (U \ P) X =
      cutBalance tail head U X - (cutBit X q - cutBit X p) := by
  induction h with
  | stop _ => simp
  | @prepend a _ _ P ha _ hf _ ih =>
    have he : U \ insert a P = (U \ P).erase a := by
      ext b
      simp only [mem_sdiff, mem_insert, mem_erase]
      tauto
    rw [he, cutBalance_erase tail head (mem_sdiff.mpr ⟨ha, hf⟩), ih]
    omega

end FlowTrail

omit [DecidableEq A] in
private theorem exists_walk_in_flow [Finite V] {S U : Finset A} {p q : V} {n : ℕ}
    (flow : UnitFlow tail head S U p q (n + 1)) :
    ∃ j, Walk (fun x y => ∃ a ∈ U, tail a = x ∧ head a = y) j p q := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let R (x y : V) := ∃ a ∈ U, tail a = x ∧ head a = y
  let X : Finset V := univ.filter (fun v => ¬∃ j, Walk R j p v)
  by_contra hnot
  have hp : p ∉ X := by
    intro hm
    exact (mem_filter.mp hm).2 ⟨0, Walk.refl _⟩
  have hq : q ∈ X := mem_filter.mpr ⟨mem_univ q, hnot⟩
  have no_enter : enteringArcs tail head U X = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨hu, hh, ht⟩ := (mem_enteringArcs tail head).mp ha
    have path : ∃ j, Walk R j p (tail a) := by
      by_contra hh
      exact ht (mem_filter.mpr ⟨mem_univ _, hh⟩)
    obtain ⟨j, hj⟩ := path
    exact (mem_filter.mp hh).2 ⟨j + 1, hj.snoc ⟨a, hu, rfl, rfl⟩⟩
  have bal := flow.2 X
  simp only [cutBalance, no_enter, card_empty, Nat.cast_zero, zero_sub, cutBit,
    if_pos hq, if_neg hp, sub_zero, mul_one] at bal
  omega

omit [DecidableEq V] in
private theorem trail_from_trace {edge : V → V → Bool} {U : Finset A}
    (selected : ∀ {x y}, edge x y = true → ∃ a ∈ U, tail a = x ∧ head a = y)
    {p q : V} {n : ℕ} {xs : List V} (run : SearchTrace edge p q n xs)
    (simple : xs.Nodup) : ∃ P, FlowTrail tail head U p q xs P := by
  induction run with
  | stop p => exact ⟨∅, .stop p⟩
  | @extend x y q m rest e trace ih =>
    obtain ⟨first, fst⟩ := trace.first
    rw [fst] at simple
    obtain ⟨a, hu, ht, hh⟩ := selected e
    obtain ⟨P, p⟩ := ih (by
      rw [fst]
      exact (List.nodup_cons.mp simple).2)
    have fresh : x ∉ rest := by
      rw [fst]
      exact (List.nodup_cons.mp simple).1
    have ha : a ∉ P := fun h => fresh (ht ▸ (p.vertices h).1)
    rw [← hh] at p
    have h : FlowTrail tail head U (tail a) q (tail a :: rest) (insert a P) :=
      .prepend hu (fun h => fresh (ht ▸ h)) ha p
    rw [ht] at h
    exact ⟨insert a P, h⟩

variable [Finite V] [LinearOrder V]

/-- Every positive integral unit flow contains an actual source-to-target path. -/
theorem unitFlow_has_trail {S U : Finset A} {p q : V} {n : ℕ}
    (flow : UnitFlow tail head S U p q (n + 1)) :
    ∃ xs P, FlowTrail tail head U p q xs P := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let R (x y : V) := ∃ a ∈ U, tail a = x ∧ head a = y
  let edge (x y : V) := decide (R x y)
  have ph : ∃ j, Walk (fun x y => edge x y = true) j p q := by
    have eq : (fun x y => edge x y = true) = R := by
      funext x y
      exact decide_eq_true_eq (p := R x y)
    rw [eq]
    exact exists_walk_in_flow tail head flow
  have short : Shortest (fun x y => edge x y = true) (Nat.find ph) p q :=
    ⟨Nat.find_spec ph, fun _ h => Nat.find_min' ph h⟩
  obtain ⟨xs, _, trace⟩ := searchTrace_complete (univ : Finset V).sort
    (fun v => (mem_sort (r := (· ≤ ·))).mpr (mem_univ v)) short
  obtain ⟨P, route⟩ := trail_from_trace tail head (fun e => of_decide_eq_true e)
    trace (trace.nodup_of_shortest short)
  exact ⟨xs, P, route⟩

/-- An integral flow of value n supplies n pairwise arc-disjoint paths. -/
theorem unitFlow_has_trails {S U : Finset A} {p q : V} {n : ℕ}
    (flow : UnitFlow tail head S U p q n) :
    ∃ (paths : Fin n → Finset A) (lists : Fin n → List V),
      (∀ i, FlowTrail tail head U p q (lists i) (paths i)) ∧
      ∀ i j, i ≠ j → Disjoint (paths i) (paths j) := by
  induction n generalizing U with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨xs, P, first⟩ := unitFlow_has_trail tail head flow
    have smaller : UnitFlow tail head S (U \ P) p q n := by
      refine ⟨(sdiff_subset (s := U) (t := P)).trans flow.1, fun X => ?_⟩
      rw [first.balance_remove X, flow.2 X, Nat.cast_succ, add_mul, one_mul, add_sub_cancel_right]
    obtain ⟨parts, lists, routes, disj⟩ := ih smaller
    refine ⟨Fin.cases P parts, Fin.cases xs lists, ?_, ?_⟩
    · intro i
      refine Fin.cases first (fun j => (routes j).restrict sdiff_subset) i
    · intro i
      refine Fin.cases (fun j ij => ?_) (fun a j ij => ?_) i
      · revert ij
        refine Fin.cases (fun ij => (ij rfl).elim) (fun b _ => ?_) j
        exact (disjoint_sdiff : Disjoint P (U \ P)).mono_right (routes b).subset
      · revert ij
        refine Fin.cases (fun _ => ?_) (fun b h => ?_) j
        · exact (disjoint_sdiff : Disjoint P (U \ P)).symm.mono_left (routes a).subset
        · exact disj a b (fun eq => h (congrArg Fin.succ eq))

end ResidualFlow
