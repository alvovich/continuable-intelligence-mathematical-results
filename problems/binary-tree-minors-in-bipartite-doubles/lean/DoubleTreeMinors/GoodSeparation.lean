import DoubleTreeMinors.RegionalBags
import DoubleTreeMinors.Linkage

/-! # Width-preserving extensions and contractions of good graph separations -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors.Separation

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The left region has a bounded path decomposition ending with the separating set. -/
def Good (S : Separation G) (w : ℕ) : Prop :=
  ∃ n, ∃ D : RegionalBags G S.left (Fin (n + 1)),
    (∀ i, (D.bag i).card ≤ w + 1) ∧ D.bag (Fin.last n) = S.middle

def Extends (S T : Separation G) : Prop := S.Before T ∧ T.middle.card ≤ S.middle.card

def MaximalGood (S : Separation G) (w : ℕ) : Prop :=
  S.Good w ∧ ∀ T, S.Extends T → T.Good w → T = S

private theorem extends_trans {S T U : Separation G} (st : S.Extends T) (tu : T.Extends U) :
    S.Extends U := ⟨before_trans st.1 tu.1, tu.2.trans st.2⟩

variable [Fintype V]

omit [Fintype V] in
/-- Every good separation admits a maximal good extension of no larger order. -/
theorem maximal_extension [Finite V] {S : Separation G} {w : ℕ} (good : S.Good w) :
    ∃ T, S.Extends T ∧ T.MaximalGood w := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let rank (T : Separation G) := T.leftᶜ.card + T.right.card
  let suitable (n : ℕ) := ∃ T, S.Extends T ∧ T.Good w ∧ rank T = n
  have hex : ∃ n, suitable n := ⟨rank S, S, ⟨S.before_refl, le_rfl⟩, good, rfl⟩
  obtain ⟨T, hT, goodT, hm⟩ := Nat.find_spec hex
  refine ⟨T, hT, goodT, fun U hU gu => ?_⟩
  have hmin := Nat.find_min' hex ⟨U, extends_trans hT hU, gu, rfl⟩
  have hr : U.right.card ≤ T.right.card := card_le_card hU.1.2
  have hlSub : U.leftᶜ ⊆ T.leftᶜ := compl_subset_compl.mpr hU.1.1
  have hl : U.leftᶜ.card ≤ T.leftᶜ.card := card_le_card hlSub
  have hh : rank T ≤ rank U := hm ▸ hmin
  change T.leftᶜ.card + T.right.card ≤ U.leftᶜ.card + U.right.card at hh
  have hlEq : U.leftᶜ = T.leftᶜ := eq_of_subset_of_card_le hlSub (by omega)
  exact ext_sets (compl_injective hlEq) (eq_of_subset_of_card_le hU.1.2 (by omega))

def zeroSeparation (G : SimpleGraph V) : Separation G where
  left := ∅
  right := univ
  covers v := Or.inr (mem_univ v)
  noncross hv := (notMem_empty _ hv).elim

theorem zero_good (G : SimpleGraph V) (w : ℕ) : (zeroSeparation G).Good w := by
  let D : RegionalBags G ∅ (Fin 1) :=
    { bag := fun _ => ∅
      sub := fun _ _ h => h
      covers := fun v hv => (notMem_empty v hv).elim
      edge := fun hv => (notMem_empty _ hv).elim
      interval := fun _ _ h _ => h }
  exact ⟨0, D, fun i => by simp [D], by simp [D, middle, zeroSeparation]⟩

omit [Fintype V] in
theorem good_right_nonempty {S : Separation G} {w : ℕ}
    (wide : ¬ HasPathwidthAtMost G w) (good : S.Good w) : S.right.Nonempty := by
  by_contra! empty
  have not_mem (v : V) : v ∉ S.right := fun hv => notMem_empty v (empty ▸ hv)
  obtain ⟨n, D, cap, _⟩ := good
  let D' : PathBags (I := Fin (n + 1)) G :=
    { bag := D.bag
      covers := fun v => D.covers v ((S.covers v).resolve_right (not_mem v))
      edge := fun e => D.edge ((S.covers _).resolve_right (not_mem _))
        ((S.covers _).resolve_right (not_mem _)) e
      interval := D.interval }
  exact wide ⟨n + 1, D', cap⟩

omit [Fintype V] in
/-- Admit one right-only vertex on the left while retaining the right side. -/
def adjoin (S : Separation G) (v : V) (hr : v ∈ S.right) : Separation G where
  left := insert v S.left
  right := S.right
  covers x := (S.covers x).imp (fun h => mem_insert_of_mem h) id
  noncross ha hna hb hnb e := by
    rcases mem_insert.mp ha with rfl | hold
    · exact hna hr
    · exact S.noncross hold hna hb (fun h => hnb (mem_insert_of_mem h)) e

omit [Fintype V] in
theorem before_adjoin (S : Separation G) (v : V) (hr : v ∈ S.right) :
    S.Before (S.adjoin v hr) := ⟨subset_insert _ _, Subset.rfl⟩

omit [Fintype V] in
theorem middle_adjoin (S : Separation G) (v : V) (hr : v ∈ S.right) :
    (S.adjoin v hr).middle = insert v S.middle := by
  ext z
  simp only [middle, adjoin, mem_inter, mem_insert]
  by_cases eq : z = v
  · subst z
    simp [hr]
  · simp [eq]

omit [Fintype V] in
/-- Forget a separating vertex without crossing an edge to the remainder. -/
def forget (S : Separation G) (u : V) (hl : u ∈ S.left)
    (neighbor : ∀ v ∈ S.right, v ∉ S.left → ¬ G.Adj u v) : Separation G where
  left := S.left
  right := S.right.erase u
  covers v := by
    rcases S.covers v with hva | hvb
    · exact Or.inl hva
    · by_cases he : v = u
      · exact Or.inl (he.symm ▸ hl)
      · exact Or.inr (mem_erase.mpr ⟨he, hvb⟩)
  noncross := by
    intro a b ha hna hb hnb e
    by_cases eq : a = u
    · subst a
      exact neighbor _ (mem_erase.mp hb).2 hnb e
    · exact S.noncross ha (fun hm => hna (mem_erase.mpr ⟨eq, hm⟩))
        (mem_erase.mp hb).2 hnb e

omit [Fintype V] in
theorem middle_forget (S : Separation G) (u : V) (hl : u ∈ S.left)
    (neighbor : ∀ v ∈ S.right, v ∉ S.left → ¬ G.Adj u v) :
    (S.forget u hl neighbor).middle = S.middle.erase u := by
  ext v
  simp only [forget, middle, mem_inter, mem_erase]
  tauto

omit [Fintype V] in
theorem good_adjoin {S : Separation G} {v : V} {w : ℕ} (hr : v ∈ S.right)
    (fresh : v ∉ S.left) (good : S.Good w) (hsize : (insert v S.middle).card ≤ w + 1) :
    (S.adjoin v hr).Good w := by
  obtain ⟨n, D, hD, final⟩ := good
  let A := insert v S.middle
  have old : S.left ⊆ (S.adjoin v hr).left := (S.before_adjoin v hr).1
  have new : A ⊆ (S.adjoin v hr).left := insert_subset_insert _ inter_subset_left
  have coverage (u : V) (hu : u ∈ (S.adjoin v hr).left) : u ∈ S.left ∨ u ∈ A := by
    rcases mem_insert.mp hu with rfl | h
    · exact Or.inr (mem_insert_self _ _)
    · exact Or.inl h
  have neighbor (u : V) (hu : u ∈ (S.adjoin v hr).left) (e : G.Adj u v) :
      u ∈ A := by
    rcases mem_insert.mp hu with rfl | h
    · exact mem_insert_self _ _
    · have hm : u ∈ S.right := by
        by_contra contra
        exact S.noncross h contra hr fresh e
      exact mem_insert_of_mem (mem_inter.mpr ⟨h, hm⟩)
  have edges {u z : V} (hu : u ∈ (S.adjoin v hr).left) (hz : z ∈ (S.adjoin v hr).left)
      (e : G.Adj u z) : u ∈ S.left ∧ z ∈ S.left ∨ u ∈ A ∧ z ∈ A := by
    by_cases uv : u ∈ S.left
    · by_cases zv : z ∈ S.left
      · exact Or.inl ⟨uv, zv⟩
      · have eq : z = v := (mem_insert.mp hz).resolve_right zv
        subst z
        exact Or.inr ⟨neighbor u hu e, mem_insert_self _ _⟩
    · have eq : u = v := (mem_insert.mp hu).resolve_right uv
      subst u
      exact Or.inr ⟨mem_insert_self _ _, neighbor z hz e.symm⟩
  have overlaps (u : V) (hu : u ∈ S.left) (huA : u ∈ A) : u ∈ D.bag (Fin.last n) := by
    rw [final]
    rcases mem_insert.mp huA with rfl | h
    · exact mem_inter.mpr ⟨hu, hr⟩
    · exact h
  let D' := D.appendLast A old new coverage edges overlaps
  refine ⟨n + 1, D', fun i => ?_, ?_⟩
  · by_cases hi : i.val < n + 1
    · rw [show D'.bag i = D.bag ⟨i.val, hi⟩ from
        RegionalBags.appendLast_earlier _ _ _ _ _ _ _ _ hi]
      exact hD ⟨i.val, hi⟩
    · simpa only [D', RegionalBags.appendLast_last _ _ _ _ _ _ _ _ hi] using hsize
  · rw [middle_adjoin]
    exact RegionalBags.appendLast_last _ _ _ _ _ _ _ _ (by simp [Fin.last])

omit [Fintype V] in
theorem good_forget {S : Separation G} {u : V} {w : ℕ} (hl : u ∈ S.left)
    (neighbor : ∀ v ∈ S.right, v ∉ S.left → ¬ G.Adj u v)
    (good : S.Good w) : (S.forget u hl neighbor).Good w := by
  obtain ⟨n, D, hD, final⟩ := good
  let A := S.middle.erase u
  have new : A ⊆ (S.forget u hl neighbor).left := (erase_subset _ _).trans inter_subset_left
  have coverage (v : V) (hv : v ∈ (S.forget u hl neighbor).left) : v ∈ S.left ∨ v ∈ A :=
    Or.inl hv
  have edges {x y : V} (hx : x ∈ (S.forget u hl neighbor).left)
      (hy : y ∈ (S.forget u hl neighbor).left) (_ : G.Adj x y) :
      x ∈ S.left ∧ y ∈ S.left ∨ x ∈ A ∧ y ∈ A := Or.inl ⟨hx, hy⟩
  have overlaps (v : V) (_ : v ∈ S.left) (h : v ∈ A) : v ∈ D.bag (Fin.last n) := by
    rw [final]
    exact erase_subset _ _ h
  let D' := D.appendLast A Subset.rfl new coverage edges overlaps
  refine ⟨n + 1, D', fun i => ?_, ?_⟩
  · by_cases hi : i.val < n + 1
    · rw [show D'.bag i = D.bag ⟨i.val, hi⟩ from
        RegionalBags.appendLast_earlier _ _ _ _ _ _ _ _ hi]
      exact hD ⟨i.val, hi⟩
    · have hbound : A.card ≤ w + 1 := by
        have h := hD (Fin.last n)
        rw [final] at h
        exact (card_le_card (erase_subset _ _)).trans h
      rw [show D'.bag i = A from RegionalBags.appendLast_last _ _ _ _ _ _ _ _ hi]
      exact hbound
  · rw [middle_forget]
    exact RegionalBags.appendLast_last _ _ _ _ _ _ _ _ (by simp [Fin.last])

end DoubleTreeMinors.Separation
