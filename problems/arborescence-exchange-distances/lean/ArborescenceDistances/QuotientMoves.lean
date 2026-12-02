import ArborescenceDistances.QuotientBounds

/-! # A single transfer between distinct classes lifts to an actual arc swap -/

namespace ArborescenceDistances

open Finset

section Counts
variable {A I : Type*} [DecidableEq A] [DecidableEq I]

/-- One unit moves from donor to recipient, leaving every other count unchanged. -/
def UnitTransfer (old new : I → ℕ) (donor recipient : I) : Prop :=
  donor ≠ recipient ∧
    ∀ i, new i + (if i = donor then 1 else 0) = old i + (if i = recipient then 1 else 0)

theorem UnitTransfer.ne_vectors {old new : I → ℕ} {donor recipient : I}
    (h : UnitTransfer old new donor recipient) : old ≠ new := by
  intro he
  have hi := h.2 donor
  simp [he, h.1] at hi

theorem counts_swap (key : A → I) {X : Finset A} {a e : A} (ha : a ∈ X) (he : e ∉ X)
    (hne : key a ≠ key e) :
    UnitTransfer (counts key X) (counts key (insert e (X.erase a))) (key a) (key e) := by
  refine ⟨hne, fun i => ?_⟩
  simpa only [counts, eq_comm (a := i)] using
    (filter_delta (p := fun a' => key a' = i) ha he)

omit [DecidableEq A] in
private theorem picked_arcs_of_transfer (key : A → I) {X Y : Finset A} {d r : I}
    (hw : UnitTransfer (counts key X) (counts key Y) d r) :
    ∃ a ∈ X, ∃ e ∉ X, key a = d ∧ key e = r := by
  have hd := hw.2 d
  have hmem : (X.filter fun a => key a = d).Nonempty := by
    apply card_pos.mp
    change 0 < counts key X d
    simp only [ite_true, if_neg hw.1, Nat.add_zero] at hd
    omega
  obtain ⟨a, h⟩ := hmem
  obtain ⟨ha, hk⟩ := mem_filter.mp h
  have hr := hw.2 r
  have hlt : (X.filter fun a => key a = r).card < (Y.filter fun a => key a = r).card := by
    change counts key X r < counts key Y r
    simp only [if_neg hw.1.symm, ite_true, Nat.add_zero] at hr
    omega
  obtain ⟨e, he, hn⟩ := not_subset.mp (fun h => (not_lt_of_ge (card_le_card h)) hlt)
  have h := mem_filter.mp he
  exact ⟨a, ha, e, fun hx => hn (mem_filter.mpr ⟨hx, h.2⟩), hk, h.2⟩

theorem realize_unit_transfer (key : A → I) {X Y : Finset A} {d r : I}
    (hw : UnitTransfer (counts key X) (counts key Y) d r) :
    ∃ a ∈ X, ∃ e ∉ X, key a = d ∧ key e = r ∧
      counts key (insert e (X.erase a)) = counts key Y := by
  obtain ⟨a, ha, e, he, hd, hr⟩ := picked_arcs_of_transfer key hw
  have hdiff : key a ≠ key e := by rw [hd, hr]; exact hw.1
  have hh := counts_swap key ha he hdiff
  rw [hd, hr] at hh
  refine ⟨a, ha, e, he, hd, hr, ?_⟩
  funext i
  exact Nat.add_right_cancel ((hh.2 i).trans (hw.2 i).symm)

end Counts

namespace Digraph
variable {V A : Type*} {b : ℕ} (D : Digraph V A b)
variable [DecidableEq V] [DecidableEq A] [Finite A]

/-- A feasible target count vector obtained by a unit transfer is realized by
one actual arc exchange from each current representative, as needed for path recovery. -/
theorem local_realize_transfer {k : ℕ} {fixed : Option V} {c : Fin (b + 1)}
    (S T X Y : D.LocalState k fixed c) {d r : Option V × V × Bool × Bool}
    (hw : UnitTransfer (D.localCounts S T X) (D.localCounts S T Y) d r) :
    ∃ U : D.LocalState k fixed c, Exchange X.1 U.1 ∧
      D.localCounts S T U = D.localCounts S T Y := by
  let key := D.refinedKey c S.1 T.1
  change UnitTransfer (counts key X.1) (counts key Y.1) d r at hw
  obtain ⟨a, ha, e, he, _, _, hswap⟩ := realize_unit_transfer key hw
  let U := insert e (X.1.erase a)
  change counts key U = counts key Y.1 at hswap
  obtain ⟨g, hg, hp⟩ := (counts_eq_iff_perm key Y.1 U).mp hswap.symm
  have hHead (a : A) : D.head (g a) = D.head a :=
    congrArg (fun p : Option V × V × Bool × Bool => p.2.1) (hg a)
  have hTail (a : A) : D.localTail c (D.tail (g a)) = D.localTail c (D.tail a) :=
    congrArg Prod.fst (hg a)
  have feasible : D.LocalFeasible k fixed c U := hp ▸ D.localFeasible_map Y.2 g hHead hTail
  exact ⟨⟨U, feasible⟩, exchange_iff_erase_insert.mpr ⟨a, ha, e, he, rfl⟩, hswap⟩

/-- Quotient adjacency is exactly a single donor-recipient transfer between feasible vectors. -/
theorem local_quotientEdge_iff_transfer {k : ℕ} {fixed : Option V} {c : Fin (b + 1)}
    (S T X Y : D.LocalState k fixed c) :
    QuotEdge (fun U V : D.LocalState k fixed c => Exchange U.1 V.1)
        (D.localCounts S T) (D.localCounts S T X) (D.localCounts S T Y) ↔
      ∃ d r, UnitTransfer (D.localCounts S T X) (D.localCounts S T Y) d r := by
  constructor
  · rintro ⟨hne, U, V, hu, hv, h⟩
    obtain ⟨a, ha, e, he, hvset⟩ := exchange_iff_erase_insert.mp h
    let key := D.refinedKey c S.1 T.1
    change counts key U.1 = counts key X.1 at hu
    change counts key V.1 = counts key Y.1 at hv
    have hk : key a ≠ key e := by
      intro heq
      apply hne
      change counts key X.1 = counts key Y.1
      rw [← hu, ← hv, hvset]
      funext i
      have hd := filter_delta (p := fun d => key d = i) ha he
      change counts key (insert e (U.1.erase a)) i + _ = counts key U.1 i + _ at hd
      rw [heq] at hd
      exact (Nat.add_right_cancel hd).symm
    refine ⟨key a, key e, ?_⟩
    change UnitTransfer (counts key X.1) (counts key Y.1) _ _
    rw [← hu, ← hv, hvset]
    exact counts_swap key ha he hk
  · rintro ⟨d, r, hw⟩
    obtain ⟨U, ht, hU⟩ := D.local_realize_transfer S T X Y hw
    exact ⟨hw.ne_vectors, X, U, rfl, hU, ht⟩

end Digraph
end ArborescenceDistances
