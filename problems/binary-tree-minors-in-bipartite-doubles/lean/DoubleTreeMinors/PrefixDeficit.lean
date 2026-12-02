import DoubleTreeMinors.IntervalWidth

/-! # The exact prefix transfer bound in a path decomposition -/

open Finset SimpleGraph

namespace DoubleTreeMinors

variable {V : Type*}

/-- Neighbors of a subset that currently hold an initial-side token. -/
noncomputable def withinNeighbors (G : SimpleGraph V) (A S : Finset V) : Finset V := by
  classical
  exact A.filter fun v => ∃ u ∈ S, G.Adj u v

@[simp] theorem mem_withinNeighbors (G : SimpleGraph V) (A S : Finset V) (v : V) :
    v ∈ withinNeighbors G A S ↔ v ∈ A ∧ ∃ u ∈ S, G.Adj u v := by
  simp [withinNeighbors]

theorem withinNeighbors_mono (G : SimpleGraph V) (A : Finset V) {S T : Finset V} (h : S ⊆ T) :
    withinNeighbors G A S ⊆ withinNeighbors G A T := by
  intro v hv
  obtain ⟨ha, u, hu, edge⟩ := (mem_withinNeighbors _ _ _ _).mp hv
  exact (mem_withinNeighbors _ _ _ _).mpr ⟨ha, u, h hu, edge⟩

theorem withinNeighbors_union [DecidableEq V] (G : SimpleGraph V) (A S T : Finset V) :
    withinNeighbors G A (S ∪ T) = withinNeighbors G A S ∪ withinNeighbors G A T := by
  ext v
  simp only [mem_withinNeighbors, mem_union]
  aesop

namespace WidthIntervals

variable [Fintype V] {G : SimpleGraph V} {k : ℕ} {I : Type*} [LinearOrder I]

/-- Selected vertices that have closed by the given position. -/
def closedBy (D : WidthIntervals G k I) (S : Finset V) (j : I) : Finset V :=
  S.filter fun v => D.last v ≤ j

@[simp] theorem mem_closedBy (D : WidthIntervals G k I) (S : Finset V) (j : I) (v : V) :
    v ∈ D.closedBy S j ↔ v ∈ S ∧ D.last v ≤ j := by
  simp [closedBy]

/-- A minimal weakly deficient set has no prefix demanding an extra width slot. -/
theorem closed_prefix_bound (D : WidthIntervals G k I) (positive : 0 < k)
    {A S : Finset V} (disjoint : Disjoint A S)
    (deficient : (withinNeighbors G A S).card ≤ S.card)
    (minimal : ∀ U ⊆ S, U.Nonempty → U ≠ S → U.card < (withinNeighbors G A U).card)
    {marker : V} (marked : marker ∈ S) :
    (withinNeighbors G A (D.closedBy S (D.last marker))).card <
      (D.closedBy S (D.last marker)).card + k := by
  classical
  let j := D.last marker
  let P := D.closedBy S j
  let R := S.filter fun v => j < D.first v
  let C := S.filter fun v => D.first v ≤ j ∧ j < D.last v
  let N := withinNeighbors G A
  change (N S).card ≤ S.card at deficient
  change ∀ U ⊆ S, U.Nonempty → U ≠ S → U.card < (N U).card at minimal
  let bag := D.bag j
  have psub : P ⊆ S := filter_subset _ _
  have rsub : R ⊆ S := filter_subset _ _
  have csub : C ⊆ S := filter_subset _ _
  have mp : marker ∈ P := (mem_closedBy _ _ _ _).mpr ⟨marked, le_rfl⟩
  have mr : marker ∉ R := by
    intro h
    exact (not_lt_of_ge (D.valid marker)) ((mem_filter.mp h).2)
  have mc : marker ∉ C := by
    intro h
    exact (lt_irrefl j) ((mem_filter.mp h).2.2)
  have mBag : marker ∈ bag := (mem_bag _ _ _).mpr ⟨D.valid marker, le_rfl⟩
  change (N P).card < P.card + k
  by_cases eq : P = S
  · rw [eq]
    exact deficient.trans_lt (by omega)
  by_contra! large
  let E := N P ∩ N R
  have Esub : E ⊆ A := fun _ h => (mem_withinNeighbors _ _ _ _).mp (mem_inter.mp h).1 |>.1
  have partition : S = P ∪ (R ∪ C) := by
    ext v
    constructor
    · intro vS
      by_cases hclose : D.last v ≤ j
      · exact mem_union_left _ ((mem_closedBy _ _ _ _).mpr ⟨vS, hclose⟩)
      · by_cases hfirst : j < D.first v
        · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨vS, hfirst⟩))
        · exact mem_union_right _ (mem_union_right _
            (mem_filter.mpr ⟨vS, le_of_not_gt hfirst, lt_of_not_ge hclose⟩))
    · intro h
      rcases mem_union.mp h with h | h
      · exact psub h
      · exact (mem_union.mp h).elim (fun hv => rsub hv) (fun hv => csub hv)
  have disjointPRC : Disjoint P (R ∪ C) := by
    refine Finset.disjoint_left.mpr fun v hv other => ?_
    have hl := (mem_closedBy _ _ _ _).mp hv |>.2
    rcases mem_union.mp other with hr | hc
    · exact (not_lt_of_ge ((D.valid v).trans hl)) ((mem_filter.mp hr).2)
    · exact (not_lt_of_ge hl) ((mem_filter.mp hc).2.2)
  have disjointRC : Disjoint R C := by
    refine Finset.disjoint_left.mpr fun _ hv hc => ?_
    exact (not_lt_of_ge ((mem_filter.mp hc).2.1)) ((mem_filter.mp hv).2)
  have countS : S.card = P.card + (R.card + C.card) := by
    rw [partition, card_union_of_disjoint disjointPRC, card_union_of_disjoint disjointRC]
  have countN : (N P).card + (N R).card ≤ (N S).card + E.card := by
    have he := card_union_add_card_inter (N P) (N R)
    have hsub := (card_le_card (withinNeighbors_mono G A (union_subset psub rsub)))
    change (N (P ∪ R)).card ≤ (N S).card at hsub
    rw [show N (P ∪ R) = N P ∪ N R from withinNeighbors_union G A P R] at hsub
    exact he.symm.le.trans (Nat.add_le_add_right hsub _)
  have cBag : C ⊆ bag := fun v hv =>
    (mem_bag _ _ _).mpr ⟨(mem_filter.mp hv).2.1, (mem_filter.mp hv).2.2.le⟩
  have eBag : E ⊆ bag := by
    intro v hv
    obtain ⟨_, u, hu, euv⟩ := (mem_withinNeighbors _ _ _ _).mp (mem_inter.mp hv).1
    obtain ⟨_, w, hw, ewv⟩ := (mem_withinNeighbors _ _ _ _).mp (mem_inter.mp hv).2
    obtain ⟨left, hul, hvl⟩ := D.edge euv
    obtain ⟨right, hwr, hvr⟩ := D.edge ewv
    exact (mem_bag _ _ _).mpr
      ⟨hvl.1.trans (hul.2.trans ((mem_closedBy _ _ _ _).mp hu).2),
        ((mem_filter.mp hw).2.trans_le (hwr.1.trans hvr.2)).le⟩
  have ceDisj : Disjoint C E := Disjoint.mono csub Esub disjoint.symm
  have notME : marker ∉ E := fun h => Finset.disjoint_left.mp disjoint (Esub h) marked
  have added : insert marker (C ∪ E) ⊆ bag := insert_subset mBag (union_subset cBag eBag)
  have cap : C.card + E.card ≤ k := by
    have h := (card_le_card added).trans (D.width j)
    rw [card_insert_of_notMem (by simp [mc, notME]), card_union_of_disjoint ceDisj] at h
    omega
  by_cases someRight : R.Nonempty
  · have neq : R ≠ S := fun e => mr (e ▸ marked)
    have small := minimal R rsub someRight neq
    omega
  · have zeroR : R.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp someRight)
    have monoN : (N P).card ≤ (N S).card := card_le_card (withinNeighbors_mono G A psub)
    have ceq : C.card = k := by omega
    have sameNeighbors : N P = N S := eq_of_subset_of_card_le
      (withinNeighbors_mono G A psub) (by omega)
    have exactBag : insert marker C = bag := by
      apply eq_of_subset_of_card_le (insert_subset mBag cBag)
      rw [card_insert_of_notMem mc, ceq]
      exact D.width j
    have bagSub : bag ⊆ S := exactBag ▸ insert_subset marked csub
    have noLater (v : V) (hv : v ∈ N S) : D.last v < j := by
      have notBag : v ∉ bag := fun h =>
        Finset.disjoint_left.mp disjoint ((mem_withinNeighbors _ _ _ _).mp hv).1 (bagSub h)
      rw [← sameNeighbors] at hv
      obtain ⟨_, u, hu, he⟩ := (mem_withinNeighbors _ _ _ _).mp hv
      obtain ⟨i, hi, hj⟩ := D.edge he
      have lo : D.first v ≤ j := hj.1.trans (hi.2.trans ((mem_closedBy _ _ _ _).mp hu).2)
      exact lt_of_not_ge (fun he => notBag ((mem_bag _ _ _).mpr ⟨lo, he⟩))
    obtain ⟨late, hLate, maxStart⟩ := exists_max_image bag D.first ⟨marker, mBag⟩
    have isolated : N {late} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hN := withinNeighbors_mono G A (singleton_subset_iff.mpr (bagSub hLate)) hv
      obtain ⟨hA, u, hu, edge⟩ := (mem_withinNeighbors _ _ _ _).mp hv
      have eq := mem_singleton.mp hu
      subst u
      obtain ⟨i, hi, hj⟩ := D.edge edge
      have precedes : i ≤ j := hj.2.trans (noLater v hN).le
      have whole : bag ⊆ D.bag i := by
        intro x hx
        obtain ⟨_, hend⟩ := (mem_bag _ _ _).mp hx
        exact (mem_bag _ _ _).mpr ⟨(maxStart x hx).trans hi.1, precedes.trans hend⟩
      have lower : bag.card = k + 1 := by rw [← exactBag, card_insert_of_notMem mc, ceq]
      have eqB := eq_of_subset_of_card_le whole ((D.width i).trans_eq lower.symm)
      exact Finset.disjoint_left.mp disjoint hA (bagSub (eqB.symm ▸ (mem_bag _ _ _).mpr hj))
    have singleNotAll : {late} ≠ S := by
      intro single
      have hML : marker = late := mem_singleton.mp (single.symm ▸ marked)
      subst late
      exact eq (subset_antisymm psub (single ▸ singleton_subset_iff.mpr mp))
    have bad := minimal {late} (singleton_subset_iff.mpr (bagSub hLate))
      (singleton_nonempty _) singleNotAll
    rw [isolated, card_empty] at bad
    omega

end WidthIntervals
end DoubleTreeMinors
