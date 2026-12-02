import DoubleTreeMinors.RegionalBags

/-! # Joining and reindexing finite path decompositions on their actual vertex regions -/

open Finset SimpleGraph

namespace DoubleTreeMinors

variable {V X : Type*} {G : SimpleGraph V} {H : SimpleGraph X}

namespace RegionalBags

variable {S T : Finset V}

/-- Reverse the path without changing any bag. -/
def reverse {n : ℕ} (D : RegionalBags G S (Fin (n + 1))) :
    RegionalBags G S (Fin (n + 1)) where
  bag i := D.bag i.rev
  sub i := D.sub i.rev
  covers v h := by
    obtain ⟨i, hi⟩ := D.covers v h
    exact ⟨i.rev, by simpa using hi⟩
  edge hu hv edge := by
    obtain ⟨i, hi, hj⟩ := D.edge hu hv edge
    exact ⟨i.rev, by simpa using hi, by simpa using hj⟩
  interval hi hj hvi hvk := D.interval (Fin.rev_le_rev.mpr hj) (Fin.rev_le_rev.mpr hi) hvk hvi

variable [DecidableEq V]

/-- Introduce a vertex and retain it in every bag of the current path. -/
def addEverywhere {I : Type*} [LinearOrder I] [Nonempty I] (D : RegionalBags G S I)
    (v : V) : RegionalBags G (insert v S) I where
  bag i := insert v (D.bag i)
  sub i := insert_subset_insert _ (D.sub i)
  covers u hu := by
    rcases mem_insert.mp hu with rfl | h
    · exact ⟨Classical.choice inferInstance, mem_insert_self _ _⟩
    · obtain ⟨i, hi⟩ := D.covers u h
      exact ⟨i, mem_insert_of_mem hi⟩
  edge := by
    intro u w hu hw edge
    by_cases huRoot : u = v <;> by_cases hwRoot : w = v
    · subst u
      subst w
      exact (edge.ne rfl).elim
    · subst u
      obtain ⟨i, hi⟩ := D.covers w ((mem_insert.mp hw).resolve_left hwRoot)
      exact ⟨i, mem_insert_self _ _, mem_insert_of_mem hi⟩
    · subst w
      obtain ⟨i, hi⟩ := D.covers u ((mem_insert.mp hu).resolve_left huRoot)
      exact ⟨i, mem_insert_of_mem hi, mem_insert_self _ _⟩
    · obtain ⟨i, h₁, h₂⟩ := D.edge ((mem_insert.mp hu).resolve_left huRoot)
        ((mem_insert.mp hw).resolve_left hwRoot) edge
      exact ⟨i, mem_insert_of_mem h₁, mem_insert_of_mem h₂⟩
  interval hij hjk hi hk := by
    rcases mem_insert.mp hi with rfl | h
    · exact mem_insert_self _ _
    · rcases mem_insert.mp hk with rfl | h'
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (D.interval hij hjk h h')

/-- Concatenate bounded paths whose regions meet only through their connecting bags. -/
def concatenate {n m : ℕ} (D : RegionalBags G S (Fin (n + 1)))
    (E : RegionalBags G T (Fin (m + 1)))
    (edges : ∀ {u v}, u ∈ S ∪ T → v ∈ S ∪ T → G.Adj u v →
      u ∈ S ∧ v ∈ S ∨ u ∈ T ∧ v ∈ T)
    (meet : ∀ v ∈ S, v ∈ T → v ∈ D.bag (Fin.last n) ∧ v ∈ E.bag 0) :
    RegionalBags G (S ∪ T) (Fin (n + m + 2)) := by
  let bag (i : Fin (n + m + 2)) :=
    if hi : i.val < n + 1 then D.bag ⟨i.val, hi⟩ else
      E.bag ⟨i.val - (n + 1), by have := i.isLt; omega⟩
  let left (i : Fin (n + 1)) : Fin (n + m + 2) := ⟨i.val, by have := i.isLt; omega⟩
  let right (i : Fin (m + 1)) : Fin (n + m + 2) := ⟨n + 1 + i.val, by have := i.isLt; omega⟩
  have ml (i : Fin (n + 1)) : bag (left i) = D.bag i := dif_pos i.isLt
  have mr (i : Fin (m + 1)) : bag (right i) = E.bag i := by
    have h : ¬ (right i).val < n + 1 := by change ¬ n + 1 + i.val < n + 1; omega
    rw [show bag (right i) = E.bag ⟨(right i).val - (n + 1), _⟩ from dif_neg h]
    apply congrArg E.bag
    apply Fin.ext
    change n + 1 + i.val - (n + 1) = i.val
    omega
  refine {
    bag := bag
    sub := ?_
    covers := ?_
    edge := ?_
    interval := ?_ }
  · intro i
    by_cases hi : i.val < n + 1
    · simpa only [bag, dif_pos hi] using (D.sub ⟨i.val, hi⟩).trans subset_union_left
    · simpa only [bag, dif_neg hi] using (E.sub ⟨i.val - (n + 1), by have := i.isLt; omega⟩).trans
        subset_union_right
  · intro u hu
    rcases mem_union.mp hu with hs | ht
    · obtain ⟨i, hi⟩ := D.covers u hs
      exact ⟨left i, (ml i).symm ▸ hi⟩
    · obtain ⟨i, hi⟩ := E.covers u ht
      exact ⟨right i, (mr i).symm ▸ hi⟩
  · intro u v hu hv e
    rcases edges hu hv e with h | h
    · obtain ⟨i, h₁, h₂⟩ := D.edge h.1 h.2 e
      exact ⟨left i, (ml i).symm ▸ h₁, (ml i).symm ▸ h₂⟩
    · obtain ⟨i, h₁, h₂⟩ := E.edge h.1 h.2 e
      exact ⟨right i, (mr i).symm ▸ h₁, (mr i).symm ▸ h₂⟩
  · intro v i j l hij hjl hvi hvl
    have h₁ : i.val ≤ j.val := hij
    have h₂ : j.val ≤ l.val := hjl
    by_cases hj : j.val < n + 1
    · have hi : i.val < n + 1 := h₁.trans_lt hj
      simp only [bag, dif_pos hi] at hvi
      simp only [bag, dif_pos hj]
      by_cases hl : l.val < n + 1
      · simp only [bag, dif_pos hl] at hvl
        exact D.interval h₁ h₂ hvi hvl
      · simp only [bag, dif_neg hl] at hvl
        exact D.interval h₁ (Fin.le_last _) hvi (meet v (D.sub _ hvi) (E.sub _ hvl)).1
    · have hl : ¬ l.val < n + 1 := by omega
      simp only [bag, dif_neg hl] at hvl
      simp only [bag, dif_neg hj]
      have hjl' : j.val - (n + 1) ≤ l.val - (n + 1) := Nat.sub_le_sub_right h₂ _
      by_cases hi : i.val < n + 1
      · simp only [bag, dif_pos hi] at hvi
        exact E.interval (Fin.zero_le _) hjl' (meet v (D.sub _ hvi) (E.sub _ hvl)).2 hvl
      · simp only [bag, dif_neg hi] at hvi
        exact E.interval (Nat.sub_le_sub_right h₁ _) hjl' hvi hvl

theorem concatenate_width {n m w : ℕ} (D : RegionalBags G S (Fin (n + 1)))
    (E : RegionalBags G T (Fin (m + 1)))
    (edges : ∀ {u v}, u ∈ S ∪ T → v ∈ S ∪ T → G.Adj u v →
      u ∈ S ∧ v ∈ S ∨ u ∈ T ∧ v ∈ T)
    (meet : ∀ v ∈ S, v ∈ T → v ∈ D.bag (Fin.last n) ∧ v ∈ E.bag 0)
    (d : ∀ i, (D.bag i).card ≤ w) (e : ∀ i, (E.bag i).card ≤ w)
    (i : Fin (n + m + 2)) : ((D.concatenate E edges meet).bag i).card ≤ w := by
  by_cases hi : i.val < n + 1
  · change (dite _ (fun h => D.bag ⟨i.val, h⟩) _).card ≤ w
    rw [dif_pos hi]
    exact d _
  · have hrest : i.val - (n + 1) < m + 1 := by have := i.isLt; omega
    change (dite (i.val < n + 1) _ (fun _ => E.bag ⟨i.val - (n + 1), hrest⟩)).card ≤ w
    rw [dif_neg hi]
    exact e _

theorem concatenate_last {n m : ℕ} (D : RegionalBags G S (Fin (n + 1)))
    (E : RegionalBags G T (Fin (m + 1)))
    (edges : ∀ {u v}, u ∈ S ∪ T → v ∈ S ∪ T → G.Adj u v →
      u ∈ S ∧ v ∈ S ∨ u ∈ T ∧ v ∈ T)
    (meet : ∀ v ∈ S, v ∈ T → v ∈ D.bag (Fin.last n) ∧ v ∈ E.bag 0) :
    (D.concatenate E edges meet).bag (Fin.last (n + m + 1)) = E.bag (Fin.last m) := by
  have h : ¬ (n + m + 1) < n + 1 := by omega
  have hEq : n + m + 1 - (n + 1) = m := by omega
  have rest : n + m + 1 - (n + 1) < m + 1 := by omega
  change dite (n + m + 1 < n + 1) _ (fun _ => E.bag ⟨_, rest⟩) = _
  rw [dif_neg h]
  exact congrArg E.bag (Fin.ext hEq)

end RegionalBags

namespace PathBags

variable [Fintype X] {I : Type*} [LinearOrder I]

/-- Use an induced copy of a graph as an actual ambient region. -/
def mapRegion (D : PathBags (I := I) H) (f : H ↪g G) :
    RegionalBags G (univ.map f.toEmbedding) I where
  bag i := (D.bag i).map f.toEmbedding
  sub _ := map_subset_map.mpr (subset_univ _)
  covers v hv := by
    obtain ⟨x, _, rfl⟩ := mem_map.mp hv
    obtain ⟨i, hi⟩ := D.covers x
    exact ⟨i, mem_map.mpr ⟨x, hi, rfl⟩⟩
  edge := by
    intro u v hu hv h
    obtain ⟨u, _, rfl⟩ := mem_map.mp hu
    obtain ⟨v, _, rfl⟩ := mem_map.mp hv
    obtain ⟨i, hu, hv⟩ := D.edge (f.map_rel_iff.mp h)
    exact ⟨i, mem_map.mpr ⟨u, hu, rfl⟩, mem_map.mpr ⟨v, hv, rfl⟩⟩
  interval := by
    intro v i j k hij hjk hi hk
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hi
    obtain ⟨x, hx, eq⟩ := mem_map.mp hk
    have he := f.injective eq
    subst x
    exact mem_map.mpr ⟨u, D.interval hij hjk hu hx, rfl⟩

end PathBags
end DoubleTreeMinors
