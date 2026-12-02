import DoubleTreeMinors.ComponentWidth
import DoubleTreeMinors.LongestMarked
import Mathlib.Data.Fin.VecNotation

/-! # The base case of the three-way witness theorem -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem connected_univ (h : G.Connected) : RegionConnected G (univ : Finset V) := by
  obtain ⟨u⟩ := h.nonempty
  refine ⟨⟨u, mem_univ _⟩, fun v _ w _ => ?_⟩
  obtain ⟨p⟩ := h.preconnected v w
  exact ⟨p, fun _ _ => mem_univ _⟩

section
variable [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem singleton_region (v : V) : RegionConnected G ({v} : Finset V) := by
  refine ⟨singleton_nonempty _, ?_⟩
  intro a ha b hb
  rw [mem_singleton.mp ha, mem_singleton.mp hb]
  exact .nil (mem_singleton_self _)

private theorem three_singleton_fork (h : G.Connected) {a b c : V}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : WalkIn G (univ \ {c}) a b) (q : WalkIn G (univ \ {b}) a c)
    (r : WalkIn G (univ \ {a}) b c) : ForkWitness G 1 univ := by
  let vertex : Fin 3 → V := ![a, b, c]
  have ninj : Function.Injective vertex := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [vertex, eq_comm]
  let pieces (i : Fin 3) := ({vertex i} : Finset V)
  have route (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      WalkIn G (univ \ pieces k) (vertex i) (vertex j) := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [vertex, pieces, p.symm, q.symm, r.symm]
  refine ForkWitness.split (h := 0) (connected_univ h) pieces (fun _ => subset_univ _) ?_ ?_ ?_
  · intro i j ne
    exact disjoint_singleton.mpr (ninj.ne ne)
  · exact fun i => .base (singleton_region _)
  · intro i j k ij ik jk
    exact ⟨vertex i, mem_singleton_self _, vertex j, mem_singleton_self _, route i j k ij ik jk⟩

private theorem fork_of_three_neighbors (h : G.Connected) {v a b c : V}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ea : G.Adj v a) (eb : G.Adj v b) (ec : G.Adj v c) :
    ForkWitness G 1 univ := by
  apply three_singleton_fork h ab ac bc
  · exact (WalkIn.edge ea.symm (by simp [ac]) (by simp [ec.ne])).trans
      (WalkIn.edge eb (by simp [ec.ne]) (by simp [bc]))
  · exact (WalkIn.edge ea.symm (by simp [ab]) (by simp [eb.ne])).trans
      (WalkIn.edge ec (by simp [eb.ne]) (by simp [Ne.symm bc]))
  · exact (WalkIn.edge eb.symm (by simp [Ne.symm ab]) (by simp [ea.ne])).trans
      (WalkIn.edge ec (by simp [ea.ne]) (by simp [Ne.symm ac]))

omit [Fintype V] [DecidableEq V] in
private theorem walked_span {a b : V} (p : G.Walk a b) {i j : ℕ} (ij : i ≤ j) :
    ∃ q : G.Walk (p.getVert i) (p.getVert j), ∀ x ∈ q.support,
      ∃ k, i ≤ k ∧ k ≤ j ∧ p.getVert k = x := by
  let q := (p.drop i).take (j - i)
  have endValid : (p.drop i).getVert (j - i) = p.getVert j := by
    rw [p.drop_getVert, Nat.add_sub_of_le ij]
  refine ⟨q.copy rfl endValid, fun x hx => ?_⟩
  rw [support_copy] at hx
  obtain ⟨k, hk, _⟩ := mem_support_iff_exists_getVert.mp hx
  change ((p.drop i).take (j - i)).getVert k = x at hk
  rw [take_getVert, p.drop_getVert] at hk
  exact ⟨i + min (j - i) k, by omega, by omega, hk⟩

private theorem span_avoids {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    {i j k : ℕ} (ij : i ≤ j) (hj : j ≤ p.length) (hk : k ≤ p.length)
    (outside : k < i ∨ j < k) :
    WalkIn G (univ \ {p.getVert k}) (p.getVert i) (p.getVert j) := by
  obtain ⟨q, edges⟩ := walked_span p ij
  refine ⟨q, fun x hx => mem_sdiff.mpr ⟨mem_univ x, fun h => ?_⟩⟩
  obtain ⟨l, h₁, h₂, he⟩ := edges x hx
  have eq := hp.getVert_injOn (h₂.trans hj) hk (he.trans (mem_singleton.mp h))
  omega

private theorem fork_of_chord (conn : G.Connected) {a b : V} {p : G.Walk a b} (simple : p.IsPath)
    {i j : ℕ} (gap : i + 1 < j) (hj : j ≤ p.length) (e : G.Adj (p.getVert i) (p.getVert j)) :
    ForkWitness G 1 univ := by
  let k := i + 1
  have hk : k ≤ p.length := by dsimp [k]; omega
  have hi : i ≤ p.length := by omega
  have ab : p.getVert i ≠ p.getVert k := by
    intro eq
    have := simple.getVert_injOn hi hk eq
    dsimp [k] at this
    omega
  have ac : p.getVert i ≠ p.getVert j := e.ne
  have bc : p.getVert k ≠ p.getVert j := by
    intro eq
    have := simple.getVert_injOn hk hj eq
    dsimp [k] at this
    omega
  exact three_singleton_fork conn ab ac bc
    (span_avoids simple (by dsimp [k]; omega) hk hj (Or.inr gap))
    (.edge e (by simp [ab]) (by simp [bc.symm]))
    (span_avoids simple gap.le hj hi (Or.inl (by dsimp [k]; omega)))

private theorem path_covers (conn : G.Connected) (no : ¬ ForkWitness G 1 univ)
    {a b : V} {p : G.Walk a b} (simple : p.IsPath)
    (largest : ∀ u v : V, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length) :
    ∀ x, x ∈ p.support := by
  intro x
  by_contra hx
  obtain ⟨r⟩ := conn.preconnected a x
  let S := p.support.toFinset
  have hs (v : V) : v ∈ S ↔ v ∈ (univ : Finset V) ∧ v ∉ Sᶜ ∧ v ∉ (∅ : Finset V) := by
    simp
  have initial : WalkIn G (univ \ (∅ : Finset V)) a x := ⟨r, fun z _ => by simp⟩
  obtain ⟨v, y, before, absent, edge⟩ := ForkWitness.bridge_leaving hs initial
    (.nil (List.mem_toFinset.mpr p.start_mem_support))
    (mem_compl.mpr (fun h => hx (List.mem_toFinset.mp h)))
  obtain ⟨q, hq⟩ := before
  have vp : v ∈ p.support := List.mem_toFinset.mp (hq v q.end_mem_support)
  have yp : y ∉ p.support := fun h => (mem_compl.mp absent) (List.mem_toFinset.mpr h)
  obtain ⟨i, hpos, hbound⟩ := mem_support_iff_exists_getVert.mp vp
  by_cases h0 : i = 0
  · have eq : v = a := hpos.symm.trans (by rw [h0, getVert_zero])
    have yrev : y ∉ p.reverse.support := by simpa using yp
    have big := largest b y (p.reverse.concat (eq ▸ edge)) (simple.reverse.concat yrev (eq ▸ edge))
    simp at big
  by_cases hn : i = p.length
  · have eq : v = b := hpos.symm.trans (by rw [hn, getVert_length])
    have big := largest a y (p.concat (eq ▸ edge)) (simple.concat yp (eq ▸ edge))
    simp at big
  let l := i - 1
  have hi : i < p.length := lt_of_le_of_ne hbound hn
  have hl : l < p.length := by dsimp [l]; omega
  have lh : l + 1 = i := by dsimp [l]; omega
  have e₁ := p.adj_getVert_succ hl
  rw [lh, hpos] at e₁
  have e₂ := p.adj_getVert_succ hi
  rw [hpos] at e₂
  have diff : p.getVert l ≠ p.getVert (i + 1) := by
    intro eq
    have := simple.getVert_injOn hl.le (Nat.succ_le_of_lt hi) eq
    dsimp [l] at this
    omega
  exact no (fork_of_three_neighbors conn diff
    (fun (h : p.getVert l = y) => yp (h ▸ p.getVert_mem_support l))
    (fun (h : p.getVert (i + 1) = y) => yp (h ▸ p.getVert_mem_support (i + 1))) e₁.symm e₂ edge)

omit [Fintype V] [DecidableEq V] in
private theorem bags_from_path {a b : V} (p : G.Walk a b) (simple : p.IsPath)
    (cover : ∀ x, x ∈ p.support)
    (consecutive : ∀ ⦃i j : ℕ⦄, i < j → j ≤ p.length →
      G.Adj (p.getVert i) (p.getVert j) → j = i + 1) :
    HasPathwidthAtMost G 1 := by
  classical
  let bag (i : Fin (p.length + 1)) : Finset V := {p.getVert i.val, p.getVert (i.val + 1)}
  have locate (v : V) : ∃ i, p.getVert i = v ∧ i ≤ p.length :=
    mem_support_iff_exists_getVert.mp (cover v)
  have mem (i : Fin (p.length + 1)) {j : ℕ} (hj : j ≤ p.length) :
      p.getVert j ∈ bag i ↔ i.val ≤ j ∧ j ≤ i.val + 1 := by
    change p.getVert j ∈ ({p.getVert i.val, p.getVert (i.val + 1)} : Finset V) ↔ _
    rw [mem_insert, mem_singleton]
    have h₁ : i.val ≤ p.length := by omega
    have eq₁ : p.getVert j = p.getVert i.val ↔ j = i.val :=
      ⟨fun h => simple.getVert_injOn hj h₁ h, congrArg _⟩
    have eq₂ : p.getVert j = p.getVert (i.val + 1) ↔ j = min (i.val + 1) p.length := by
      have changeEnd : p.getVert (i.val + 1) = p.getVert (min (i.val + 1) p.length) := by
        by_cases le : i.val + 1 ≤ p.length
        · rw [min_eq_left le]
        · rw [min_eq_right (by omega), getVert_length, p.getVert_of_length_le (by omega)]
      rw [changeEnd]
      have le : min (i.val + 1) p.length ≤ p.length := min_le_right _ _
      exact ⟨fun h => simple.getVert_injOn hj le h, congrArg _⟩
    rw [eq₁, eq₂]
    omega
  let E : PathBags (I := Fin (p.length + 1)) G :=
    { bag := bag
      covers := fun v => by
        obtain ⟨i, rfl, hi⟩ := locate v
        exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, (mem _ hi).mpr ⟨le_rfl, Nat.le_succ _⟩⟩
      edge := fun {u v} e => by
        obtain ⟨i, rfl, hi⟩ := locate u
        obtain ⟨j, rfl, hj⟩ := locate v
        rcases lt_trichotomy i j with h | rfl | h
        · obtain rfl := consecutive h hj e
          exact ⟨⟨i, Nat.lt_succ_of_le hi⟩,
            (mem _ hi).mpr (by simp), (mem _ hj).mpr (by simp)⟩
        · exact (e.ne rfl).elim
        · obtain rfl := consecutive h hi e.symm
          exact ⟨⟨j, Nat.lt_succ_of_le hj⟩,
            (mem _ hi).mpr (by simp), (mem _ hj).mpr (by simp)⟩
      interval := fun {v i j k} ij jk vi vk => by
        obtain ⟨l, rfl, hl⟩ := locate v
        have h₁ := ((mem k hl).mp vk).1
        have h₂ := ((mem i hl).mp vi).2
        exact (mem j hl).mpr ⟨(show j.val ≤ k.val from jk).trans h₁,
          h₂.trans (Nat.add_le_add_right (show i.val ≤ j.val from ij) _)⟩ }
  exact ⟨_, E, fun i => Finset.card_insert_le _ _ |>.trans (by simp)⟩

/-- A connected graph either has pathwidth at most one or has a three-way witness. -/
theorem width_one_or_fork (conn : G.Connected) :
    HasPathwidthAtMost G 1 ∨ ForkWitness G 1 univ := by
  classical
  by_cases found : ForkWitness G 1 univ
  · exact Or.inr found
  · apply Or.inl
    obtain ⟨v⟩ := conn.nonempty
    obtain ⟨a, b, p, hp, _, max⟩ := Marked.exists_longest (T := G) (A := fun _ _ => True)
      ⟨v, v, Walk.nil, by simp, Marked.nil _ _⟩
    have big (u v : V) (q : G.Walk u v) (hs : q.IsPath) : q.length ≤ p.length :=
      max u v q hs (fun _ _ => trivial)
    refine bags_from_path p hp (path_covers conn found hp big) (fun i j h bound e => ?_)
    by_contra! neq
    exact found (fork_of_chord conn hp (by omega) bound e)

end

end DoubleTreeMinors
