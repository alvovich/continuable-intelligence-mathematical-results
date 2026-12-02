import ArborescenceDistances.Dag

/-! # Safe extension under the directed incoming-cut condition -/

namespace ArborescenceDistances

open Finset

variable {V A : Type*} [DecidableEq V] [DecidableEq A]
variable (tail head : A → V)

/-- Incoming cut of a vertex set, with parallel arcs counted separately. -/
def enteringArcs (R : Finset A) (X : Finset V) : Finset A :=
  R.filter fun a => head a ∈ X ∧ tail a ∉ X

omit [DecidableEq A] in
@[simp] theorem mem_enteringArcs {R : Finset A} {X : Finset V} {a : A} :
    a ∈ enteringArcs tail head R X ↔ a ∈ R ∧ head a ∈ X ∧ tail a ∉ X := by
  simp [enteringArcs]

omit [DecidableEq A] in
private theorem cut_sum (R : Finset A) (X : Finset V) :
    (enteringArcs tail head R X).card =
      ∑ a ∈ R, if head a ∈ X ∧ tail a ∉ X then 1 else 0 := by
  unfold enteringArcs
  rw [card_eq_sum_ones, sum_filter]

omit [DecidableEq A] in
/-- Incoming directed cuts are submodular, by contribution of each identifier. -/
theorem cut_submod (R : Finset A) (X Y : Finset V) :
    (enteringArcs tail head R (X ∩ Y)).card + (enteringArcs tail head R (X ∪ Y)).card ≤
      (enteringArcs tail head R X).card + (enteringArcs tail head R Y).card := by
  simp only [cut_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  by_cases hx : head a ∈ X <;> by_cases hy : head a ∈ Y <;>
    by_cases tx : tail a ∈ X <;> by_cases ty : tail a ∈ Y <;>
    simp [hx, hy, tx, ty]

/-- A partial tree rooted at `root` has already reached `T`. The remaining cuts
require one more entering arc precisely when the set still misses `T`. -/
def GrowthCuts (R : Finset A) (root : V) (T : Finset V) (k : ℕ) : Prop :=
  ∀ X : Finset V, X.Nonempty → root ∉ X →
    k + (if Disjoint X T then 1 else 0) ≤ (enteringArcs tail head R X).card

/-- A tight cut meeting the reached set blocks an entering extension. -/
def GrowthBlocker (R : Finset A) (root : V) (T : Finset V) (k : ℕ)
    (a : A) (X : Finset V) : Prop :=
  root ∉ X ∧ ¬Disjoint X T ∧ (enteringArcs tail head R X).card = k ∧
    a ∈ enteringArcs tail head R X

omit [DecidableEq A] in
theorem cut_growth_from_outside [Fintype V] {R : Finset A} {root : V} {T : Finset V} {k : ℕ}
    (cuts : GrowthCuts tail head R root T k) (hroot : root ∈ T) (hT : T ≠ univ) :
    ∃ a ∈ R, tail a ∈ T ∧ head a ∉ T := by
  let X := univ \ T
  have hx : X.Nonempty := by
    obtain ⟨v, _, hv⟩ := not_subset.mp (show ¬univ ⊆ T from fun h =>
      hT (Subset.antisymm (subset_univ _) h))
    exact ⟨v, mem_sdiff.mpr ⟨mem_univ _, hv⟩⟩
  have hrootX : root ∉ X := fun h => (mem_sdiff.mp h).2 hroot
  have hd : Disjoint X T := disjoint_sdiff.symm
  have hcut := cuts X hx hrootX
  rw [if_pos hd] at hcut
  obtain ⟨a, ha⟩ := card_pos.mp ((Nat.zero_lt_succ k).trans_le hcut)
  obtain ⟨hr, hh, ht⟩ := (mem_enteringArcs tail head).mp ha
  exact ⟨a, hr, of_not_not (fun hn => ht (mem_sdiff.mpr ⟨mem_univ _, hn⟩)), (mem_sdiff.mp hh).2⟩

omit [DecidableEq A] in
/-- A blocking cut contains an internal extension from a reached vertex. -/
theorem crossing_in_blocker {R : Finset A} {root : V} {T : Finset V} {k : ℕ}
    (cuts : GrowthCuts tail head R root T k) {a : A} (hh : head a ∉ T)
    {X : Finset V} (hx : GrowthBlocker tail head R root T k a X) :
    ∃ e ∈ R, tail e ∈ X ∧ tail e ∈ T ∧ head e ∈ X ∧ head e ∉ T := by
  classical
  let Y := X \ T
  have hya : head a ∈ Y :=
    mem_sdiff.mpr ⟨((mem_enteringArcs tail head).mp hx.2.2.2).2.1, hh⟩
  have hyroot : root ∉ Y := fun h => hx.1 (mem_sdiff.mp h).1
  have hycut := cuts Y ⟨head a, hya⟩ hyroot
  have hd : Disjoint Y T := disjoint_sdiff.symm
  rw [if_pos hd] at hycut
  have hlt : (enteringArcs tail head R X).card < (enteringArcs tail head R Y).card := by
    rw [hx.2.2.1]
    omega
  obtain ⟨e, he, heX⟩ := not_subset.mp (fun h => (not_lt_of_ge (card_le_card h)) hlt)
  obtain ⟨heR, hey, hty⟩ := (mem_enteringArcs tail head).mp he
  have hex := mem_sdiff.mp hey
  have htX : tail e ∈ X := by
    by_contra h
    exact heX ((mem_enteringArcs tail head).mpr ⟨heR, hex.1, h⟩)
  exact ⟨e, heR, htX, of_not_not (fun hn => hty (mem_sdiff.mpr ⟨htX, hn⟩)), hex.1, hex.2⟩

omit [DecidableEq A] in
/-- The crossing of two blockers gives a smaller blocker for the internal extension. -/
theorem blocker_inter {R : Finset A} {root : V} {T : Finset V} {k : ℕ}
    (cuts : GrowthCuts tail head R root T k) {a e : A} {X Y : Finset V}
    (hx : GrowthBlocker tail head R root T k a X)
    (hy : GrowthBlocker tail head R root T k e Y)
    (heh : head e ∈ X) (het : tail e ∈ X) :
    GrowthBlocker tail head R root T k e (X ∩ Y) ∧ (X ∩ Y).card < X.card := by
  obtain ⟨heR, headY, tailY⟩ := (mem_enteringArcs tail head).mp hy.2.2.2
  have hhead : head e ∈ X ∩ Y := mem_inter.mpr ⟨heh, headY⟩
  have hroot : root ∉ X ∩ Y := fun hm => hx.1 (mem_inter.mp hm).1
  have hunion : root ∉ X ∪ Y := fun h => (mem_union.mp h).elim hx.1 hy.1
  have hni := cuts (X ∩ Y) ⟨head e, hhead⟩ hroot
  have hnu := cuts (X ∪ Y) ⟨head e, mem_union_left _ heh⟩ hunion
  have hcut := cut_submod tail head R X Y
  rw [hx.2.2.1, hy.2.2.1] at hcut
  have hi : (enteringArcs tail head R (X ∩ Y)).card ≤ k := by omega
  have hiDisj : ¬ Disjoint (X ∩ Y) T := by
    intro h
    rw [if_pos h] at hni
    omega
  rw [if_neg hiDisj] at hni
  refine ⟨⟨hroot, hiDisj, by omega, (mem_enteringArcs tail head).mpr
    ⟨heR, hhead, fun h => tailY (mem_inter.mp h).2⟩⟩, ?_⟩
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, ?_⟩
  intro h
  exact tailY (mem_inter.mp (h.symm ▸ het)).2

omit [DecidableEq A] in
/-- There is an outgoing extension which enters no tight cut meeting the partial tree. -/
theorem exists_unblocked_growth [Fintype V] {R : Finset A} {root : V} {T : Finset V} {k : ℕ}
    (cuts : GrowthCuts tail head R root T k) (hroot : root ∈ T) (hT : T ≠ univ) :
    ∃ a ∈ R, tail a ∈ T ∧ head a ∉ T ∧
      ∀ X, ¬ GrowthBlocker tail head R root T k a X := by
  classical
  by_contra! hbad
  let P := fun n : ℕ => ∃ (a : A) (X : Finset V),
    a ∈ R ∧ tail a ∈ T ∧ head a ∉ T ∧ GrowthBlocker tail head R root T k a X ∧ X.card = n
  have hP : ∃ n, P n := by
    obtain ⟨a, ha, ht, hh⟩ := cut_growth_from_outside tail head cuts hroot hT
    obtain ⟨X, hX⟩ := hbad a ha ht hh
    exact ⟨_, a, X, ha, ht, hh, hX, rfl⟩
  obtain ⟨a, X, _, _, hh, hX, hcard⟩ := Nat.find_spec hP
  obtain ⟨e, he, htx, ht, hhx, hhe⟩ := crossing_in_blocker tail head cuts hh hX
  obtain ⟨Y, hY⟩ := hbad e he ht hhe
  obtain ⟨hI, hl⟩ := blocker_inter tail head cuts hX hY hhx htx
  have hbound := Nat.find_min' hP (show P (X ∩ Y).card from
    ⟨e, X ∩ Y, he, ht, hhe, hI, rfl⟩)
  omega

/-- The unblocked extension preserves all residual inequalities in the enlarged tree. -/
theorem growthCuts_erase_insert {R : Finset A} {root : V} {T : Finset V} {k : ℕ}
    (cuts : GrowthCuts tail head R root T k) {a : A}
    (unblocked : ∀ X, ¬ GrowthBlocker tail head R root T k a X) :
    GrowthCuts tail head (R.erase a) root (insert (head a) T) k := by
  intro X hX hroot
  have hc := cuts X hX hroot
  by_cases hin : a ∈ enteringArcs tail head R X
  · have he : head a ∈ X := ((mem_enteringArcs tail head).mp hin).2.1
    have nh : ¬ Disjoint X (insert (head a) T) :=
      fun h => (disjoint_left.mp h) he (mem_insert_self _ _)
    rw [if_neg nh, enteringArcs, filter_erase]
    change k ≤ ((enteringArcs tail head R X).erase a).card
    rw [card_erase_of_mem hin]
    by_cases hd : Disjoint X T
    · rw [if_pos hd] at hc
      omega
    · rw [if_neg hd] at hc
      have hne : (enteringArcs tail head R X).card ≠ k :=
        fun heq => unblocked X ⟨hroot, hd, heq, hin⟩
      omega
  · have heq : enteringArcs tail head (R.erase a) X = enteringArcs tail head R X := by
      unfold enteringArcs
      rw [filter_erase]
      exact erase_eq_of_notMem hin
    rw [heq]
    by_cases hd : Disjoint X (insert (head a) T)
    · rw [if_pos hd]
      rw [if_pos (hd.mono_right (subset_insert _ _))] at hc
      exact hc
    · rw [if_neg hd]
      omega

end ArborescenceDistances
