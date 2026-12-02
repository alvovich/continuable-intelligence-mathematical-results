import TwoMoveBipartite.Components

namespace TwoMoveBipartite

open scoped symmDiff

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

theorem union_sdiff_self {H X : Finset V} (hd : Disjoint H X) : (H ∪ X) \ H = X := by
  simpa only [← diff_of_subset Finset.subset_union_left] using union_diff_of_disjoint hd

theorem union_sdiff_of_subset {P Q : Finset V} (h : P ⊆ Q) : P ∪ (Q \ P) = Q := by
  ext v
  simp only [Finset.mem_union, Finset.mem_sdiff]
  exact ⟨fun hv => hv.elim (fun hv => h hv) And.left, fun hv => by
    by_cases hp : v ∈ P
    · exact Or.inl hp
    · exact Or.inr ⟨hv, hp⟩⟩

omit [DecidableEq V] in
theorem disjoint_of_optional {H O X : Finset V} (hO : ∀ ⦃v⦄, v ∈ O ↔ v ∉ H)
    (hX : X ⊆ O) : Disjoint H X := by
  rw [Finset.disjoint_left]
  exact fun _ hH hx => hO.mp (hX hx) hH

/-- A common upper neighbor has precisely the two indicated move supports. -/
theorem common_upper_iff {R P Q O : Finset V} {a b : V}
    (ha : a ∈ Q \ P) (hb : b ∈ P \ Q)
    (hO : ∀ ⦃v⦄, v ∈ O ↔ v ∉ P ∪ Q) :
    (∃ Z, P ∪ Q ⊆ Z ∧ Upper G R Z ∧ Move G P Z ∧ Move G Q Z) ↔
      ∃ X ⊆ O, Feasible G R (P ∪ Q) (Q \ P) (P \ Q) a b X := by
  have hdP : (P ∪ Q) \ P = Q \ P := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hdQ : (P ∪ Q) \ Q = P \ Q := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  constructor
  · rintro ⟨Z, hZ, hU, hPZ, hQZ⟩
    let X := Z \ (P ∪ Q)
    have hXO : X ⊆ O := fun _ hv => hO.mpr (Finset.mem_sdiff.mp hv).2
    have hZX : (P ∪ Q) ∪ X = Z := union_sdiff_of_subset hZ
    have hd := disjoint_of_optional hO hXO
    rw [Move, diff_of_subset (Finset.subset_union_left.trans hZ), ← hZX,
      add_sdiff Finset.subset_union_left hd, hdP] at hPZ
    rw [Move, diff_of_subset (Finset.subset_union_right.trans hZ), ← hZX,
      add_sdiff Finset.subset_union_right hd, hdQ] at hQZ
    exact ⟨X, hXO, hZX ▸ hU, Finset.mem_union_left _ ha, Finset.mem_union_left _ hb, hPZ, hQZ⟩
  · rintro ⟨X, hXO, hX⟩
    have hd := disjoint_of_optional hO hXO
    refine ⟨(P ∪ Q) ∪ X, Finset.subset_union_left, hX.1, ?_, ?_⟩
    · rw [Move, diff_of_subset (Finset.subset_union_left.trans Finset.subset_union_left),
        add_sdiff Finset.subset_union_left hd, hdP]
      exact hX.2.2.2.1
    · rw [Move, diff_of_subset (Finset.subset_union_right.trans Finset.subset_union_left),
        add_sdiff Finset.subset_union_right hd, hdQ]
      exact hX.2.2.2.2

theorem common_upper_pruning {R P Q O : Finset V} {a b : V}
    (hP : Upper G R P) (hQ : Upper G R Q)
    (ha : a ∈ Q \ P) (hb : b ∈ P \ Q)
    (hO : ∀ ⦃v⦄, v ∈ O ↔ v ∉ P ∪ Q) :
    (∃ Z, P ∪ Q ⊆ Z ∧ Upper G R Z ∧ Move G P Z ∧ Move G Q Z) ↔
      let A := Q \ P
      let B := P \ Q
      let X := surviving G R (P ∪ Q) A B a b O
      (∀ v ∈ A, Within G (A ∪ X) a v) ∧ (∀ v ∈ B, Within G (B ∪ X) b v) := by
  rw [common_upper_iff ha hb hO, surviving_exact _ _ _ _ _ _ _ _ (upper_union hP hQ)]
  exact ⟨fun h => h.2.2,
    fun h => ⟨Finset.mem_union_left _ ha, Finset.mem_union_left _ hb, h⟩⟩

/-- Flipping one whole component of a comparable endpoint difference preserves feasibility. -/
theorem upper_add_difference_component {R P Q : Finset V} {a : V}
    (hP : Upper G R P) (hQ : Upper G R Q) :
    Upper G R (P ∪ component G (Q \ P) a) := by
  intro u v he hu
  rcases Finset.mem_union.mp hu with hu | hu
  · exact Finset.mem_union_left _ (hP he hu)
  · by_cases hv : v ∈ P
    · exact Finset.mem_union_left _ hv
    · have hq := hQ he (Finset.mem_sdiff.mp (component_subset G (Q \ P) a hu)).1
      exact Finset.mem_union_right _ (component_closed hu (Finset.mem_sdiff.mpr ⟨hq, hv⟩) he.1)

theorem union_sdiff_cancel_component (P Q C : Finset V) :
    Q \ (P ∪ C) = (Q \ P) \ C := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

theorem component_of_partition {D X Y : Finset V} {a : V}
    (hD : D = X ∪ Y) (ha : a ∈ X) (hc : Connected G X)
    (hcross : ∀ ⦃u v⦄, u ∈ X → v ∈ Y → ¬G.Adj u v) :
    component G D a = X := by
  apply Finset.Subset.antisymm
  · intro v hv
    exact (mem_component.mp hv).stays ha fun _ _ _ hv he hu => by
      rw [hD, Finset.mem_union] at hv
      exact hv.elim id (fun hv => (hcross hu hv he).elim)
  · apply connected_subset_component hc _ ha
    rw [hD]
    exact Finset.subset_union_left

/-- The interval case at threshold two is decided by one endpoint-difference component. -/
theorem interval_two {R P Q : Finset V} {a : V} (hPQ : P ⊆ Q) (ha : a ∈ Q \ P)
    (hP : Upper G R P) (hQ : Upper G R Q) :
    (Move G P Q ∨ ∃ Z, P ⊆ Z ∧ Z ⊆ Q ∧ Upper G R Z ∧ Move G P Z ∧ Move G Q Z) ↔
      Connected G (Q \ P) ∨ Connected G ((Q \ P) \ component G (Q \ P) a) := by
  constructor
  · intro h
    rcases h with h | ⟨Z, hPZ, hZQ, _, hcX, hcY⟩
    · exact Or.inl (by simpa only [Move, diff_of_subset hPQ] using h)
    let X := Z \ P
    let Y := Q \ Z
    have hcX : Connected G X := by simpa only [Move, diff_of_subset hPZ] using hcX
    have hcY : Connected G Y := by
      simpa only [Move, diff_of_subset hZQ] using hcY.symm
    have hD : Q \ P = X ∪ Y := by
      ext v
      simp only [X, Y, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hq, hp⟩
        by_cases hz : v ∈ Z
        · exact Or.inl ⟨hz, hp⟩
        · exact Or.inr ⟨hq, hz⟩
      · rintro (⟨hz, hp⟩ | ⟨hq, hz⟩)
        · exact ⟨hZQ hz, hp⟩
        · exact ⟨hq, fun hp => hz (hPZ hp)⟩
    have hd : Disjoint X Y := by
      rw [Finset.disjoint_left]
      exact fun _ hx hy => (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hx).1
    by_cases he : ∃ u ∈ X, ∃ v ∈ Y, G.Adj u v
    · obtain ⟨u, hu, v, hv, h⟩ := he
      rw [hD]
      exact Or.inl (connected_of_linked hcX hcY hu hv
        (Within.edge (Finset.mem_union_left _ hu) (Finset.mem_union_right _ hv) h))
    · have hxy : ∀ ⦃u v⦄, u ∈ X → v ∈ Y → ¬G.Adj u v :=
        fun u v hu hv huv => he ⟨u, hu, v, hv, huv⟩
      have ha' := Finset.mem_union.mp (hD ▸ ha)
      rcases ha' with haX | haY
      · rw [component_of_partition hD haX hcX hxy]
        apply Or.inr
        rw [hD, union_sdiff_self hd]
        exact hcY
      · have hD' : Q \ P = Y ∪ X := hD.trans (Finset.union_comm _ _)
        rw [component_of_partition hD' haY hcY (fun _ _ hu hv h => hxy hv hu h.symm)]
        apply Or.inr
        rw [hD', union_sdiff_self hd.symm]
        exact hcX
  · rintro (h | h)
    · exact Or.inl (by simpa only [Move, diff_of_subset hPQ] using h)
    let C := component G (Q \ P) a
    have hC : C ⊆ Q \ P := component_subset G (Q \ P) a
    have hd : Disjoint P C := by
      rw [Finset.disjoint_left]
      exact fun _ hp hc => (Finset.mem_sdiff.mp (hC hc)).2 hp
    have hZQ : P ∪ C ⊆ Q :=
      Finset.union_subset hPQ (fun _ hc => (Finset.mem_sdiff.mp (hC hc)).1)
    refine Or.inr ⟨P ∪ C, Finset.subset_union_left, hZQ,
      upper_add_difference_component (a := a) hP hQ, ?_, ?_⟩
    · unfold Move
      rw [union_diff_of_disjoint hd]
      exact component_connected ha
    · rw [Move, symmDiff_comm, diff_of_subset hZQ, union_sdiff_cancel_component]
      exact h

end TwoMoveBipartite
