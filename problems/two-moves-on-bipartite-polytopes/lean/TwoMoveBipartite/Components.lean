import TwoMoveBipartite.Pruning

namespace TwoMoveBipartite

variable {V : Type*} {G : SimpleGraph V} {X Y : Finset V} {a b c : V}

theorem component_connected (ha : a ∈ X) : Connected G (component G X a) := by
  have haC := mem_component.mpr (Within.refl (G := G) ha)
  refine ⟨a, haC, fun b hb => ⟨haC, hb, ?_⟩⟩
  obtain ⟨_, _, hw⟩ := mem_component.mp hb
  clear hb
  induction hw with
  | refl => exact .refl
  | tail hwalk he ih =>
    have hu := mem_component.mpr (show Within G X a _ from ⟨ha, he.1, hwalk⟩)
    have hv := mem_component.mpr ((mem_component.mp hu).trans (Within.edge he.1 he.2.1 he.2.2))
    exact (ih he.1).tail ⟨hu, hv, he.2.2⟩

theorem component_closed (ha : a ∈ component G X c) (hb : b ∈ X) (he : G.Adj a b) :
    b ∈ component G X c := by
  have hw := mem_component.mp ha
  exact mem_component.mpr (hw.trans (Within.edge hw.2.1 hb he))

theorem connected_subset_component (h : Connected G Y) (hYX : Y ⊆ X) (ha : a ∈ Y) :
    Y ⊆ component G X a :=
  fun _ hv => mem_component.mpr ((h.from ha hv).mono hYX)

theorem connected_of_linked [DecidableEq V] (hX : Connected G X) (hY : Connected G Y)
    (ha : a ∈ X) (hb : b ∈ Y) (h : Within G (X ∪ Y) a b) :
    Connected G (X ∪ Y) := by
  refine ⟨a, Finset.mem_union_left _ ha, fun v hv => ?_⟩
  rcases Finset.mem_union.mp hv with hv | hv
  · exact (hX.from ha hv).mono Finset.subset_union_left
  · exact h.trans ((hY.from hb hv).mono Finset.subset_union_right)

theorem connected_enlarge [DecidableEq V] {D X C : Finset V}
    (hD : Connected G (D ∪ X)) (hC : Connected G C) (hXC : X ⊆ C) (ha : a ∈ X) :
    Connected G (D ∪ C) := by
  refine ⟨a, Finset.mem_union_right _ (hXC ha), fun v hv => ?_⟩
  rcases Finset.mem_union.mp hv with hv | hv
  · exact (hD.from (Finset.mem_union_right _ ha) (Finset.mem_union_left _ hv)).mono
      (Finset.union_subset_union Finset.Subset.rfl hXC)
  · exact (hC.from (hXC ha) hv).mono Finset.subset_union_right

theorem within_restrict (h : Within G X a b) (ha : a ∈ Y)
    (preserve : ∀ ⦃u v⦄, u ∈ X → v ∈ X → G.Adj u v → u ∈ Y → v ∈ Y) :
    Within G Y a b := by
  obtain ⟨haX, _, hw⟩ := h
  induction hw with
  | refl => exact Within.refl ha
  | tail _ he ih =>
    have hu := ih he.1
    exact hu.trans (Within.edge hu.2.1 (preserve he.1 he.2.1 he.2.2 hu.2.1) he.2.2)

theorem component_eq_of_mem (ha : a ∈ component G X b) :
    component G X a = component G X b := by
  ext v
  rw [mem_component, mem_component]
  exact ⟨(mem_component.mp ha).trans, (mem_component.mp ha).symm.trans⟩

variable [DecidableEq V]

/-- A connected optional component joins the forced difference precisely by
touching every component of that difference. -/
theorem connected_union_iff_touches {D C : Finset V} (hC : Connected G C)
    (hdis : Disjoint D C) :
    Connected G (D ∪ C) ↔
      ∀ d ∈ D, ∃ u ∈ component G D d, ∃ v ∈ C, G.Adj u v := by
  constructor
  · intro h d hd
    obtain ⟨c, hc, _⟩ := hC
    by_contra hnone
    have hw := h.from (Finset.mem_union_left _ hd) (Finset.mem_union_right _ hc)
    have hdC := mem_component.mpr (Within.refl (G := G) hd)
    have hs := hw.stays (P := fun u => u ∈ component G D d) hdC
      (fun _ _ _ hv he hu => by
        rcases Finset.mem_union.mp hv with hv | hv
        · exact component_closed hu hv he
        · exact (hnone ⟨_, hu, _, hv, he⟩).elim)
    exact Finset.disjoint_left.mp hdis (component_subset G D d hs) hc
  · intro h
    obtain ⟨c, hc, hreach⟩ := hC
    refine ⟨c, Finset.mem_union_right _ hc, fun d hd => ?_⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · obtain ⟨u, hu, v, hv, he⟩ := h d hd
      exact ((hreach v hv).mono Finset.subset_union_right).trans
        ((Within.edge (Finset.mem_union_right _ hv)
          (Finset.mem_union_left _ (component_subset G D d hu)) he.symm).trans
          ((mem_component.mp hu).symm.mono Finset.subset_union_left))
    · exact (hreach d hd).mono Finset.subset_union_right

theorem upper_add_component {R Q O : Finset V} (hQ : Upper G R Q)
    (hO : ∀ ⦃v⦄, v ∈ O ↔ v ∉ Q) (a : V) :
    Upper G R (Q ∪ component G O a) := by
  classical
  intro u v he hu
  rcases Finset.mem_union.mp hu with h | h
  · exact Finset.mem_union_left _ (hQ he h)
  · by_cases hv : v ∈ Q
    · exact Finset.mem_union_left _ hv
    · exact Finset.mem_union_right _ (component_closed h (hO.mpr hv) he.1)

theorem add_sdiff {P Q X : Finset V} (hPQ : P ⊆ Q)
    (hX : Disjoint Q X) : (Q ∪ X) \ P = (Q \ P) ∪ X := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨hv | hv, hp⟩
    · exact Or.inl ⟨hv, hp⟩
    · exact Or.inr hv
  · rintro (⟨hv, hp⟩ | hv)
    · exact ⟨Or.inl hv, hp⟩
    · exact ⟨Or.inr hv, fun hp => Finset.disjoint_left.mp hX (hPQ hp) hv⟩

open scoped symmDiff

theorem diff_of_subset {P Q : Finset V} (h : P ⊆ Q) : P ∆ Q = Q \ P := by
  ext v
  simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
  exact ⟨fun h' => h'.elim (fun hp => (hp.2 (h hp.1)).elim) id, Or.inr⟩

theorem union_diff_of_disjoint {Q C : Finset V} (h : Disjoint Q C) :
    Q ∆ (Q ∪ C) = C := by
  rw [diff_of_subset Finset.subset_union_left]
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun hv => hv.1.resolve_left hv.2,
    fun hv => ⟨Or.inr hv, fun hq => Finset.disjoint_left.mp h hq hv⟩⟩

theorem common_upper_comparable {R P Q O : Finset V} (hPQ : P ⊆ Q)
    (hQ : Upper G R Q) (hO : ∀ ⦃v⦄, v ∈ O ↔ v ∉ Q) :
    (∃ Z, Q ⊆ Z ∧ Upper G R Z ∧ Move G P Z ∧ Move G Q Z) ↔
      ∃ a ∈ O, Connected G ((Q \ P) ∪ component G O a) := by
  constructor
  · rintro ⟨Z, hQZ, _, hPZ, hM⟩
    have hX : Connected G (Z \ Q) := by simpa only [Move, diff_of_subset hQZ] using hM
    obtain ⟨a, ha, haX⟩ := hX
    have hXO : Z \ Q ⊆ O := fun _ hv => hO.mpr (Finset.mem_sdiff.mp hv).2
    have hXC := connected_subset_component ⟨a, ha, haX⟩ hXO ha
    have hZX : Z = Q ∪ (Z \ Q) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hz
        by_cases hq : v ∈ Q
        · exact Or.inl hq
        · exact Or.inr ⟨hz, hq⟩
      · exact fun h => h.elim (fun hq => hQZ hq) And.left
    have hdis : Disjoint Q (Z \ Q) := by
      rw [Finset.disjoint_left]
      exact fun _ hq hv => (Finset.mem_sdiff.mp hv).2 hq
    have hD : Connected G ((Q \ P) ∪ (Z \ Q)) := by
      unfold Move at hPZ
      rw [diff_of_subset (hPQ.trans hQZ), hZX, add_sdiff hPQ hdis] at hPZ
      exact hPZ
    exact ⟨a, hXO ha, connected_enlarge hD (component_connected (hXO ha)) hXC ha⟩
  · rintro ⟨a, ha, h⟩
    let C := component G O a
    have hd : Disjoint Q C := by
      rw [Finset.disjoint_left]
      exact fun _ hq hc => hO.mp (component_subset G O a hc) hq
    refine ⟨Q ∪ C, Finset.subset_union_left, upper_add_component hQ hO a, ?_, ?_⟩
    · unfold Move
      rwa [diff_of_subset (hPQ.trans Finset.subset_union_left), add_sdiff hPQ hd]
    · unfold Move
      rw [union_diff_of_disjoint hd]
      exact component_connected ha

end TwoMoveBipartite
