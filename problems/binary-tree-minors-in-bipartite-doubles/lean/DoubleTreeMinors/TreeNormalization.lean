import DoubleTreeMinors.TreeHostSplit

/-! # A bounded decomposition with connected host graphs on both sides of each index edge -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors.TreeBags

variable {V I F : Type*} {G : SimpleGraph V} {T : SimpleGraph I} [Fintype I]
variable (D : TreeBags G T)

open scoped Classical in
private theorem fewer_after_splitting [Fintype F] {x : I} {P : SimpleGraph (SplitNode I x F)}
    (E : TreeBags G P) {w : ℕ} (cap : (D.bag x).card ≤ w + 1)
    (old : ∀ q, E.bag (.inl q) = D.bag q.val)
    (new : ∀ c, (E.bag (.inr c)).card < (D.bag x).card) :
    FatLess (E.fatness w) (D.fatness w) := by
  classical
  let anchor : Fin (w + 2) := ⟨(D.bag x).card, by omega⟩
  let fiberE (k : Fin (w + 2)) := {i : SplitNode I x F // (E.bag i).card = k.val}
  let fiberD (k : Fin (w + 2)) := {i : I // (D.bag i).card = k.val}
  have decode (k : Fin (w + 2)) (hk : anchor ≤ k) (i : fiberE k) :
      ∃ q : {q : I // q ≠ x}, i.val = Sum.inl q := by
    rcases i with ⟨q | c, h⟩
    · exact ⟨q, rfl⟩
    · change (E.bag (.inr c)).card = k.val at h
      have hn := new c
      change (D.bag x).card ≤ k.val at hk
      omega
  let toOld (k : Fin (w + 2)) (hk : anchor ≤ k) (i : fiberE k) : fiberD k :=
    let q := Classical.choose (decode k hk i)
    ⟨q.val, by
      have h : i.val = Sum.inl q := Classical.choose_spec (decode k hk i)
      have size := i.property
      change (E.bag i.val).card = k.val at size
      rwa [h, old] at size⟩
  have injective (k : Fin (w + 2)) (hk : anchor ≤ k) : Function.Injective (toOld k hk) := by
    intro i j he
    have eq : (Classical.choose (decode k hk i)).val = (Classical.choose (decode k hk j)).val :=
      congrArg (fun v : fiberD k => v.val) he
    apply Subtype.ext
    exact (Classical.choose_spec (decode k hk i)).trans
      ((congrArg Sum.inl (Subtype.ext eq)).trans (Classical.choose_spec (decode k hk j)).symm)
  refine ⟨anchor, ?_, ?_⟩
  · intro k hk
    change Fintype.card (fiberE k) = Fintype.card (fiberD k)
    have surj : Function.Surjective (toOld k hk.le) := by
      intro j
      have neq : j.val ≠ x := by
        intro same
        have hh := j.property
        change (D.bag j.val).card = k.val at hh
        rw [same] at hh
        exact hk.ne' (Fin.ext hh.symm)
      let q : {q : I // q ≠ x} := ⟨j.val, neq⟩
      let i : fiberE k := ⟨.inl q, (congrArg Finset.card (old q)).trans j.property⟩
      have eq := Classical.choose_spec (decode k hk.le i)
      have hq : q = Classical.choose (decode k hk.le i) := Sum.inl.inj eq
      exact ⟨i, Subtype.ext
        (congrArg (fun t : {q : I // q ≠ x} => t.val) hq.symm)⟩
    exact Fintype.card_congr (Equiv.ofBijective _ ⟨injective k hk.le, surj⟩)
  · change Fintype.card (fiberE anchor) < Fintype.card (fiberD anchor)
    apply Fintype.card_lt_of_injective_not_surjective (toOld anchor le_rfl)
      (injective anchor le_rfl)
    intro surj
    obtain ⟨i, he⟩ := surj ⟨x, rfl⟩
    exact (Classical.choose (decode anchor le_rfl i)).property
      (congrArg (fun v : fiberD anchor => v.val) he)

variable [Fintype V] {x y : I}

private theorem forget_empty_half (edge : T.Adj x y) (empty : D.halfHost x y = ∅) {w : ℕ}
    (fit : ∀ i, (D.bag i).card ≤ w + 1) :
    ∃ P : SimpleGraph (halfIndices T y x : Set I), ∃ E : TreeBags G P,
      (∀ i, (E.bag i).card ≤ w + 1) ∧ FatLess (E.fatness w) (D.fatness w) := by
  classical
  let S := halfIndices T y x
  let P := T.induce (S : Set I)
  let view : P →g T := ⟨Subtype.val, fun h => h⟩
  have emptyBag (i : I) (hi : i ∈ halfIndices T x y) : D.bag i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have h := D.mem_halfHost.mpr ⟨i, hi, hv⟩
    exact notMem_empty _ (empty ▸ h)
  have coverage (i : I) {v : V} (hv : v ∈ D.bag i) : i ∈ S := by
    rcases D.half_covers x y i with h | h
    · exact (notMem_empty _ (emptyBag i h ▸ hv)).elim
    · exact h
  let E : TreeBags G P :=
    { is_tree := ⟨(half_connected (T := T) y x).induce_connected, D.is_tree.isAcyclic.induce _⟩
      bag := fun i => D.bag i.val
      covers := fun v => by
        obtain ⟨i, hv⟩ := D.covers v
        exact ⟨⟨i, coverage i hv⟩, hv⟩
      edge := fun e => by
        obtain ⟨i, hv, hu⟩ := D.edge e
        exact ⟨⟨i, coverage i hv⟩, hv, hu⟩
      interval := fun p simple hu hv q hq =>
        D.interval (p.map view) (simple.map Subtype.val_injective) hu hv q.val
          (by rw [Walk.support_map]; exact List.mem_map_of_mem hq) }
  have represent (k : Fin (w + 2)) {i : I} (h : (D.bag i).card = k.val) (positive : 0 < k) :
      i ∈ S := by
    rcases D.half_covers x y i with a | b
    · rw [emptyBag i a, card_empty] at h
      have hp : 0 < k.val := positive
      omega
    · exact b
  let injection (k : Fin (w + 2)) : {i : (S : Set I) // (E.bag i).card = k.val} →
      {i : I // (D.bag i).card = k.val} := fun ⟨i, h⟩ => ⟨i.val, h⟩
  have inj (k : Fin (w + 2)) : Function.Injective (injection k) :=
    fun _ _ eq => Subtype.ext (Subtype.ext
      (congrArg (fun t : {i : I // (D.bag i).card = k.val} => t.val) eq))
  refine ⟨P, E, fun i => fit i.val, ⟨0, ?_, ?_⟩⟩
  · intro k positive
    change Fintype.card {i : (S : Set I) // (E.bag i).card = k.val} =
      Fintype.card {i : I // (D.bag i).card = k.val}
    exact Fintype.card_congr (Equiv.ofBijective (injection k)
      ⟨inj k, fun ⟨i, hi⟩ => ⟨⟨⟨i, represent k hi positive⟩, hi⟩, rfl⟩⟩)
  · change Fintype.card {i : (S : Set I) // (E.bag i).card = 0} <
      Fintype.card {i : I // (D.bag i).card = 0}
    apply Fintype.card_lt_of_injective_not_surjective (injection 0) (inj 0)
    intro surj
    have size : (D.bag x).card = 0 := by rw [emptyBag x (mem_halfIndices.mpr .rfl), card_empty]
    obtain ⟨u, he⟩ := surj ⟨x, size⟩
    have eq : u.val.val = x := congrArg Subtype.val he
    have no : x ∉ halfIndices T y x := D.branch_excludes edge
    have yes : u.val.val ∈ halfIndices T y x := u.val.property
    exact no (eq ▸ yes)

/-- The connected-side normalization of finite bounded tree decompositions. -/
theorem exists_connected_side_decomp (connected : G.Connected) {w : ℕ}
    (given : HasTreewidthAtMost G w) :
    ∃ n, ∃ T : SimpleGraph (Fin n), ∃ D : TreeBags G T, (∀ i, (D.bag i).card ≤ w + 1) ∧
      ∀ x y, T.Adj x y → (G.induce (D.halfHost x y : Set V)).Connected := by
  classical
  obtain ⟨n, T, D, fit, min⟩ := exists_min_fatness G given
  have noSmaller (m : ℕ) (Q : SimpleGraph (Fin m)) (E : TreeBags G Q)
      (cap : ∀ i, (E.bag i).card ≤ w + 1) : ¬ FatLess (E.fatness w) (D.fatness w) :=
    min E cap
  refine ⟨n, T, D, fit, ?_⟩
  by_contra! bad
  let prop (s : ℕ) := ∃ x y, T.Adj x y ∧
    ¬ (G.induce (D.halfHost x y : Set V)).Connected ∧ (halfIndices T x y).card = s
  have err : ∃ s, prop s := by
    obtain ⟨a, b, edge, h⟩ := bad
    exact ⟨_, a, b, edge, h, rfl⟩
  obtain ⟨x, y, edge, no, best⟩ := Nat.find_spec err
  by_cases some : (D.halfHost x y).Nonempty
  · have childConn (z : Fin n) (adj : T.Adj x z) (ne : z ≠ y) :
        (G.induce (D.halfHost z x : Set V)).Connected := by
      by_contra noSub
      have h := Nat.find_min' err (show prop (halfIndices T z x).card from
        ⟨z, x, adj.symm, noSub, rfl⟩)
      rw [← best] at h
      exact (not_lt_of_ge h) (D.branch_card_lt_opposite edge adj ne)
    obtain ⟨assign, part, valid, strict⟩ :=
      D.split_of_disconnected_side connected edge some no childConn
    let E := D.splitBags assign edge valid
    let : Fintype (G.induce (D.halfHost x y : Set V)).ConnectedComponent :=
      Fintype.ofFinite _
    have cap (i : SplitNode (Fin n) x _) : (E.bag i).card ≤ w + 1 := by
      cases i with
      | inl q => exact fit q.val
      | inr c => exact (strict c).le.trans (fit x)
    have less := D.fewer_after_splitting E (fit x) (fun _ => rfl) strict
    obtain ⟨m, Q, E', cap', eq⟩ := E.finite_ordinal_reindex w cap
    apply noSmaller m Q E' cap'
    rw [eq]
    convert less using 1
    exact congrArg (fun inst => @fatness _ _ _ _ inst w E) (Subsingleton.elim _ _)
  · have empty := not_nonempty_iff_eq_empty.mp some
    obtain ⟨P, E, width, shrink⟩ := D.forget_empty_half edge empty fit
    obtain ⟨m, Q, E', cap', eq⟩ := E.finite_ordinal_reindex w width
    apply noSmaller m Q E' cap'
    rw [eq]
    exact shrink

end DoubleTreeMinors.TreeBags
