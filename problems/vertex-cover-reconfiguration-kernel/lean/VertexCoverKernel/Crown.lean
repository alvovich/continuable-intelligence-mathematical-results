import VertexCoverKernel.Model
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Int.LeastGreatest

/-!
# Endpoint crowns and their size certificates

The Hall-deficiency argument is an existence proof. A bipartite maximum
matching and alternating reachability construct the same kind of certificate.
-/

namespace VertexCoverKernel

open Finset

variable {V : Type*} [DecidableEq V]

/-- Neighbors of a source set lying in a specified target set. -/
noncomputable def neighbors (G : SimpleGraph V) (D U : Finset V) : Finset V := by
  classical
  exact D.filter fun d => ∃ u ∈ U, G.Adj u d

omit [DecidableEq V] in
theorem mem_neighbors {G : SimpleGraph V} {D U : Finset V} {v : V} :
    v ∈ neighbors G D U ↔ v ∈ D ∧ ∃ u ∈ U, G.Adj u v := by
  classical
  exact mem_filter

omit [DecidableEq V] in
theorem neighbors_subset (G : SimpleGraph V) (D U : Finset V) :
    neighbors G D U ⊆ D :=
  fun _ hv => (mem_neighbors.mp hv).1

theorem neighbors_union (G : SimpleGraph V) (D U W : Finset V) :
    neighbors G D (U ∪ W) = neighbors G D U ∪ neighbors G D W := by
  ext v
  simp only [mem_neighbors, mem_union]
  constructor
  · rintro ⟨hv, u, hu | hu, hadj⟩
    · exact Or.inl ⟨hv, u, hu, hadj⟩
    · exact Or.inr ⟨hv, u, hu, hadj⟩
  · rintro (⟨hv, u, hu, hadj⟩ | ⟨hv, u, hu, hadj⟩)
    · exact ⟨hv, u, Or.inl hu, hadj⟩
    · exact ⟨hv, u, Or.inr hu, hadj⟩

theorem neighbors_sdiff_target (G : SimpleGraph V) (D H U : Finset V) :
    neighbors G (D \ H) U = neighbors G D U \ H := by
  ext v
  simp only [mem_neighbors, mem_sdiff]
  tauto

/-- A matching specified by its injection on the saturated side. -/
structure Saturates (G : SimpleGraph V) (D U : Finset V) where
  partner : D → V
  injective : Function.Injective partner
  mem_right (d : D) : partner d ∈ U
  adjacent (d : D) : G.Adj d (partner d)

omit [DecidableEq V] in
theorem Saturates.card_le {G : SimpleGraph V} {D U : Finset V}
    (m : Saturates G D U) : D.card ≤ U.card := by
  simpa using Fintype.card_le_of_injective
    (fun d : D => (⟨m.partner d, m.mem_right d⟩ : U))
    (fun a b h => m.injective (congrArg Subtype.val h))

omit [DecidableEq V] in
theorem hall {G : SimpleGraph V} {D U : Finset V}
    (h : ∀ S ⊆ D, S.card ≤ (neighbors G U S).card) : Nonempty (Saturates G D U) := by
  classical
  let allowed (d : D) := neighbors G U {d.val}
  have hHall (S : Finset D) : S.card ≤ (S.biUnion allowed).card := by
    let val : D ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hS : S.map val ⊆ D := by
      intro d hd
      obtain ⟨a, _, rfl⟩ := mem_map.mp hd
      exact a.property
    have hN : S.biUnion allowed = neighbors G U (S.map val) := by
      ext v
      simp only [mem_biUnion, allowed, mem_neighbors, mem_singleton, exists_eq_left, mem_map]
      constructor
      · rintro ⟨a, ha, hv, hadj⟩
        exact ⟨hv, a.val, ⟨a, ha, rfl⟩, hadj⟩
      · rintro ⟨hv, d, ⟨a, ha, rfl⟩, hadj⟩
        exact ⟨a, ha, hv, hadj⟩
    rw [hN, ← card_map val]
    exact h _ hS
  obtain ⟨f, hf, hfa⟩ := (all_card_le_biUnion_card_iff_exists_injective allowed).mp hHall
  refine ⟨⟨f, hf, ?_, ?_⟩⟩
  · intro a
    exact (mem_neighbors.mp (hfa a)).1
  · intro a
    obtain ⟨_, b, hb, hab⟩ := mem_neighbors.mp (hfa a)
    rw [mem_singleton.mp hb] at hab
    exact hab

/-- Choose a maximum-deficiency outside set. Its head and its outside
remainder have matchings in the required opposite directions. -/
theorem exists_deficiency_crown (G : SimpleGraph V) (D U : Finset V) :
    ∃ W ⊆ U, let H := neighbors G D W
      Nonempty (Saturates G H W) ∧ Nonempty (Saturates G (U \ W) (D \ H)) := by
  classical
  let deficiency (S : Finset V) := (S.card : ℤ) - (neighbors G D S).card
  let attained (d : ℤ) := ∃ S ⊆ U, deficiency S = d
  have hb : ∃ b : ℤ, ∀ z, attained z → z ≤ b := by
    refine ⟨U.card, ?_⟩
    rintro z ⟨S, hS, rfl⟩
    have hcard := card_le_card hS
    dsimp [deficiency]
    omega
  have he : ∃ z, attained z := ⟨deficiency ∅, ∅, empty_subset _, rfl⟩
  obtain ⟨d, ⟨W, hWU, hWd⟩, hmax⟩ := Int.exists_greatest_of_bdd hb he
  let H := neighbors G D W
  have extremal (S : Finset V) (hS : S ⊆ U) :
      (S.card : ℤ) - (neighbors G D S).card ≤ (W.card : ℤ) - H.card :=
    (hmax _ ⟨S, hS, rfl⟩).trans_eq hWd.symm
  refine ⟨W, hWU, hall ?_, hall ?_⟩
  · intro J hJH
    let K := neighbors G W J
    have hKW : K ⊆ W := neighbors_subset G W J
    have hN : neighbors G D (W \ K) ⊆ H \ J := by
      intro d hd
      obtain ⟨hdD, w, hw, hwd⟩ := mem_neighbors.mp hd
      obtain ⟨hwW, hwK⟩ := mem_sdiff.mp hw
      exact mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨hdD, w, hwW, hwd⟩,
        fun hdJ => hwK (mem_neighbors.mpr ⟨hwW, d, hdJ, hwd.symm⟩)⟩
    have hex := extremal (W \ K) (sdiff_subset.trans hWU)
    have hcard := card_le_card hN
    rw [card_sdiff_of_subset hJH] at hcard
    change (neighbors G D (W \ K)).card ≤ H.card - J.card at hcard
    rw [card_sdiff_of_subset hKW] at hex
    have hcJ := card_le_card hJH
    change J.card ≤ H.card at hcJ
    have hcK := card_le_card hKW
    change J.card ≤ K.card
    omega
  · intro P hP
    have hPU : P ⊆ U := hP.trans sdiff_subset
    have hdis : Disjoint W P := by
      rw [disjoint_left]
      intro p hpW hpP
      exact (mem_sdiff.mp (hP hpP)).2 hpW
    have hex := extremal (W ∪ P) (union_subset hWU hPU)
    rw [card_union_of_disjoint hdis, neighbors_union] at hex
    change ((W.card + P.card : ℕ) : ℤ) - ((H ∪ neighbors G D P).card : ℤ) ≤
      (W.card : ℤ) - H.card at hex
    have hunion : H ∪ neighbors G D P = H ∪ (neighbors G D P \ H) := by
      ext v
      simp only [mem_union, mem_sdiff]
      tauto
    have hdisN : Disjoint H (neighbors G D P \ H) := disjoint_sdiff
    rw [hunion, card_union_of_disjoint hdisN] at hex
    rw [neighbors_sdiff_target]
    change P.card ≤ (neighbors G D P \ H).card
    omega

/-- A crown whose independent side is outside both endpoints and whose head
is inside both endpoints. The remainder matching proves the size bound. -/
structure EndpointCrown (G : SimpleGraph V) (V₀ S T W H : Finset V) where
  outside : W ⊆ V₀ \ (S ∪ T)
  common : H ⊆ S ∩ T
  neighborhood : ∀ ⦃w v⦄, w ∈ W → v ∈ V₀ → G.Adj w v → v ∈ H
  headMatching : Saturates G H W
  remainderMatching : Saturates G ((V₀ \ (S ∪ T)) \ W) ((S ∩ T) \ H)

/-- Both endpoint cover predicates force every outside neighbor to be common. -/
theorem outside_neighbor_common {G : SimpleGraph V} {V₀ S T : Finset V}
    (hS : CoverOn G V₀ S) (hT : CoverOn G V₀ T) {w v : V}
    (hw : w ∈ V₀ \ (S ∪ T)) (hv : v ∈ V₀) (hadj : G.Adj w v) :
    v ∈ S ∩ T := by
  obtain ⟨hwV, hwb⟩ := mem_sdiff.mp hw
  have hS' := (hS.2 hwV hv hadj).resolve_left (fun h => hwb (mem_union_left T h))
  have hT' := (hT.2 hwV hv hadj).resolve_left (fun h => hwb (mem_union_right S h))
  exact mem_inter.mpr ⟨hS', hT'⟩

theorem exists_endpoint_crown {G : SimpleGraph V} {V₀ S T : Finset V}
    (hS : CoverOn G V₀ S) (hT : CoverOn G V₀ T) :
    ∃ W H, Nonempty (EndpointCrown G V₀ S T W H) := by
  obtain ⟨W, hw, ⟨mh⟩, ⟨mr⟩⟩ := exists_deficiency_crown G (S ∩ T) (V₀ \ (S ∪ T))
  let H := neighbors G (S ∩ T) W
  refine ⟨W, H, ⟨⟨hw, neighbors_subset G _ _, ?_, mh, mr⟩⟩⟩
  intro w v hww hv hadj
  exact mem_neighbors.mpr ⟨outside_neighbor_common hS hT (hw hww) hv hadj, w, hww, hadj⟩

end VertexCoverKernel
