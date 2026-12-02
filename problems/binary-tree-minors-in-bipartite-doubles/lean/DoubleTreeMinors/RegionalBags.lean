import DoubleTreeMinors.Tar
import DoubleTreeMinors.Separations
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! # Path decomposition bags on a specified region -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors

variable {V : Type*} {G : SimpleGraph V}

/-- Path decomposition represented in the ambient vertex type. -/
structure RegionalBags (G : SimpleGraph V) (S : Finset V) (I : Type*) [LinearOrder I] where
  bag : I → Finset V
  sub : ∀ i, bag i ⊆ S
  covers : ∀ v ∈ S, ∃ i, v ∈ bag i
  edge : ∀ {u v}, u ∈ S → v ∈ S → G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i
  interval : ∀ {v i j k}, i ≤ j → j ≤ k → v ∈ bag i → v ∈ bag k → v ∈ bag j

namespace RegionalBags

variable {I : Type*} [LinearOrder I] {S T : Finset V}

/-- A path contained in a region visits every intermediate index between its two ends. -/
theorem path_hits_bag (D : RegionalBags G S I) {a b : V} (p : G.Walk a b)
    (inside : ∀ v ∈ p.support, v ∈ S) {i j k : I} (hij : i ≤ j) (hjk : j ≤ k)
    (hi : a ∈ D.bag i) (hk : b ∈ D.bag k) : ∃ v ∈ p.support, v ∈ D.bag j := by
  induction p generalizing i with
  | nil => exact ⟨_, start_mem_support _, D.interval hij hjk hi hk⟩
  | @cons u v b e q ih =>
    have tailInside (w : V) (hw : w ∈ q.support) : w ∈ S :=
      inside w (List.mem_cons_of_mem _ hw)
    obtain ⟨r, hu, hv⟩ := D.edge (inside _ (Walk.start_mem_support _))
      (tailInside v q.start_mem_support) e
    by_cases hr : j ≤ r
    · exact ⟨u, Walk.start_mem_support _, D.interval hij hr hi hu⟩
    · obtain ⟨x, hx, hmem⟩ := ih tailInside (le_of_not_ge hr) hv hk
      exact ⟨x, List.mem_cons_of_mem _ hx, hmem⟩

open scoped Classical in
/-- A bag after contracting each connected piece to its designated vertex. -/
noncomputable def contractedBag (T : Finset V) (fiber : V → Set V)
    (A : Finset V) : Finset V :=
  T.filter fun v => ∃ u ∈ A, u ∈ fiber v

@[simp] theorem mem_contractedBag (T : Finset V) (fiber : V → Set V)
    (A : Finset V) (v : V) :
    v ∈ contractedBag T fiber A ↔ v ∈ T ∧ ∃ u ∈ A, u ∈ fiber v := by
  simp [contractedBag]

/-- Disjoint connected pieces preserve bag size under contraction. -/
theorem card_contractedBag_le {T A : Finset V} {fiber : V → Set V}
    (disj : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → Disjoint (fiber u) (fiber v)) :
    (contractedBag T fiber A).card ≤ A.card := by
  classical
  let pick (v : V) : V := if h : ∃ u ∈ A, u ∈ fiber v then Classical.choose h else v
  have pick_mem {v : V} (hv : v ∈ contractedBag T fiber A) :
      pick v ∈ A ∧ pick v ∈ fiber v := by
    have ex := (mem_contractedBag T fiber A v).mp hv
    simp only [pick, dif_pos ex.2]
    exact Classical.choose_spec ex.2
  apply card_le_card_of_injOn pick (fun _ hv => (pick_mem hv).1)
  intro u hu v hv eq
  by_contra ne
  exact Set.disjoint_left.mp
    (disj u ((mem_contractedBag T fiber A u).mp hu).1
      v ((mem_contractedBag T fiber A v).mp hv).1 ne)
    (pick_mem hu).2 (eq.symm ▸ (pick_mem hv).2)

/-- Contracting pairwise disjoint connected pieces gives a decomposition on their centers. -/
noncomputable def contract (D : RegionalBags G S I) {fiber : V → Set V}
    (center : ∀ v ∈ T, v ∈ fiber v)
    (inside : ∀ v ∈ T, ∀ u ∈ fiber v, u ∈ S)
    (conn : ∀ v ∈ T, (G.induce (fiber v)).Connected) : RegionalBags G T I := by
  let bag (i : I) := contractedBag T fiber (D.bag i)
  have memBag (v : V) (i : I) : v ∈ bag i ↔ v ∈ T ∧ ∃ u ∈ D.bag i, u ∈ fiber v :=
    mem_contractedBag _ _ _ _
  have pathBetween {v u w : V} (hv : v ∈ T) (hu : u ∈ fiber v) (hw : w ∈ fiber v) :
      ∃ p : G.Walk u w, ∀ x ∈ p.support, x ∈ fiber v := by
    let view : G.induce (fiber v) →g G := ⟨Subtype.val, fun h => h⟩
    obtain ⟨p⟩ := (conn v hv).preconnected ⟨u, hu⟩ ⟨w, hw⟩
    refine ⟨p.map view, fun x hx => ?_⟩
    rw [Walk.support_map] at hx
    obtain ⟨original, _, rfl⟩ := List.mem_map.mp hx
    exact original.property
  exact {
    bag := bag
    sub := fun i _ h => ((memBag _ i).mp h).1
    covers := fun v hv => by
      obtain ⟨i, hi⟩ := D.covers v (inside v hv v (center v hv))
      exact ⟨i, (memBag _ i).mpr ⟨hv, v, hi, center v hv⟩⟩
    edge := fun hu hv e => by
      obtain ⟨i, hui, hvi⟩ := D.edge
        (inside _ hu _ (center _ hu)) (inside _ hv _ (center _ hv)) e
      exact ⟨i, (memBag _ i).mpr ⟨hu, _, hui, center _ hu⟩,
        (memBag _ i).mpr ⟨hv, _, hvi, center _ hv⟩⟩
    interval := by
      intro v i j k hij hjk hi hk
      obtain ⟨hv, u, hu, hframe⟩ := (memBag v i).mp hi
      obtain ⟨_, w, hw, hframe'⟩ := (memBag v k).mp hk
      obtain ⟨p, hp⟩ := pathBetween hv hframe hframe'
      obtain ⟨x, hx, hj⟩ := D.path_hits_bag p (fun x hx => inside v hv x (hp x hx)) hij hjk hu hw
      exact (memBag v j).mpr ⟨hv, x, hj, hp x hx⟩ }

/-- Append one terminal bag while admitting any newly covered vertices. -/
noncomputable def appendLast {n : ℕ} (D : RegionalBags G S (Fin (n + 1)))
    (A : Finset V) (old : S ⊆ T) (new : A ⊆ T) (cover : ∀ v ∈ T, v ∈ S ∨ v ∈ A)
    (newEdges : ∀ {u v}, u ∈ T → v ∈ T → G.Adj u v →
      u ∈ S ∧ v ∈ S ∨ u ∈ A ∧ v ∈ A)
    (interval : ∀ v ∈ S, v ∈ A → v ∈ D.bag (Fin.last n)) :
    RegionalBags G T (Fin (n + 2)) := by
  let bag (i : Fin (n + 2)) := if hi : i.val < n + 1 then D.bag ⟨i.val, hi⟩ else A
  have earlier (i : Fin (n + 1)) : bag i.castSucc = D.bag i := dif_pos i.isLt
  have last : bag (Fin.last (n + 1)) = A := by simp [bag, Fin.last]
  refine {
    bag := bag
    sub := ?_
    covers := ?_
    edge := ?_
    interval := ?_
  }
  · intro i
    by_cases hi : i.val < n + 1
    · simpa only [bag, dif_pos hi] using (D.sub ⟨i.val, hi⟩).trans old
    · simpa only [bag, dif_neg hi] using new
  · intro v hv
    rcases cover v hv with h | h
    · obtain ⟨i, hi⟩ := D.covers v h
      exact ⟨i.castSucc, earlier i ▸ hi⟩
    · exact ⟨Fin.last _, last ▸ h⟩
  · intro u v hu hv e
    rcases newEdges hu hv e with h | h
    · obtain ⟨i, hui, hvi⟩ := D.edge h.1 h.2 e
      exact ⟨i.castSucc, earlier i ▸ hui, earlier i ▸ hvi⟩
    · exact ⟨Fin.last _, last ▸ h.1, last ▸ h.2⟩
  · intro v i j k hij hjk hi hk
    by_cases hj : j.val < n + 1
    · have hival : i.val ≤ j.val := hij
      have hkl : j.val ≤ k.val := hjk
      have hi' : i.val < n + 1 := by omega
      simp only [bag, dif_pos hj]
      simp only [bag, dif_pos hi'] at hi
      by_cases hk' : k.val < n + 1
      · simp only [bag, dif_pos hk'] at hk
        exact D.interval (Fin.le_def.mpr hival) (Fin.le_def.mpr hkl) hi hk
      · simp only [bag, dif_neg hk'] at hk
        exact D.interval (Fin.le_def.mpr hival) (Fin.le_last _)
          hi (interval v (D.sub _ hi) hk)
    · have hj' : j = k := by
        apply Fin.ext
        have hn := k.isLt
        change j.val ≤ k.val at hjk
        omega
      exact hj' ▸ hk

theorem appendLast_earlier {n : ℕ} (D : RegionalBags G S (Fin (n + 1)))
    (A : Finset V) (old : S ⊆ T) (new : A ⊆ T) (cover : ∀ v ∈ T, v ∈ S ∨ v ∈ A)
    (newEdges : ∀ {u v}, u ∈ T → v ∈ T → G.Adj u v →
      u ∈ S ∧ v ∈ S ∨ u ∈ A ∧ v ∈ A)
    (interval : ∀ v ∈ S, v ∈ A → v ∈ D.bag (Fin.last n)) (i : Fin (n + 2))
    (hi : i.val < n + 1) :
    (D.appendLast A old new cover newEdges interval).bag i = D.bag ⟨i.val, hi⟩ := by
  exact dif_pos hi

theorem appendLast_last {n : ℕ} (D : RegionalBags G S (Fin (n + 1)))
    (A : Finset V) (old : S ⊆ T) (new : A ⊆ T) (cover : ∀ v ∈ T, v ∈ S ∨ v ∈ A)
    (newEdges : ∀ {u v}, u ∈ T → v ∈ T → G.Adj u v →
      u ∈ S ∧ v ∈ S ∨ u ∈ A ∧ v ∈ A)
    (interval : ∀ v ∈ S, v ∈ A → v ∈ D.bag (Fin.last n))
    (i : Fin (n + 2)) (hi : ¬ i.val < n + 1) :
    (D.appendLast A old new cover newEdges interval).bag i = A := by
  exact dif_neg hi

end RegionalBags
end DoubleTreeMinors
