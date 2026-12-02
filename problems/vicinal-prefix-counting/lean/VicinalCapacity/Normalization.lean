import VicinalCapacity.Model
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Interval.Finset.Fin

namespace VicinalCapacity

open Function Relation
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι] {length : ι → ℕ}

def Jump (G : SimpleGraph (Vertex length)) (S T : Finset (Vertex length)) : Prop :=
  G.IsIndepSet (↑S : Set (Vertex length)) ∧ G.IsIndepSet (↑T : Set (Vertex length)) ∧
    ∃ u ∈ S, ∃ v ∉ S, T = insert v (S.erase u)

def Slide (G : SimpleGraph (Vertex length)) (S T : Finset (Vertex length)) : Prop :=
  G.IsIndepSet (↑S : Set (Vertex length)) ∧ G.IsIndepSet (↑T : Set (Vertex length)) ∧
    ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ T = insert v (S.erase u)

def weight (S : Finset (Vertex length)) : ℕ := ∑ x ∈ S, x.2.val

def Downward (S : Finset (Vertex length)) : Prop :=
  ∀ i (p q : Fin (length i)), p ≤ q → (⟨i, q⟩ : Vertex length) ∈ S →
    (⟨i, p⟩ : Vertex length) ∈ S

def occupancy (S : Finset (Vertex length)) (i : ι) : ℕ :=
  (S.filter (fun v => v.1 = i)).card

theorem jump_card {G : SimpleGraph (Vertex length)} {S T : Finset (Vertex length)}
    (h : Jump G S T) : T.card = S.card := by
  obtain ⟨_, _, u, hu, v, hv, rfl⟩ := h
  have he : v ∉ S.erase u := fun hm => hv (Finset.mem_of_mem_erase hm)
  rw [Finset.card_insert_of_notMem he, Finset.card_erase_add_one hu]

theorem swap_earlier {G : SimpleGraph (Vertex length)} (hchain : OrderedChains G)
    {S : Finset (Vertex length)} (hS : G.IsIndepSet (↑S : Set (Vertex length)))
    {i : ι} {p q : Fin (length i)} (hpq : p ≤ q)
    (hq : (⟨i, q⟩ : Vertex length) ∈ S) (hp : (⟨i, p⟩ : Vertex length) ∉ S) :
    Jump G S (insert ⟨i, p⟩ (S.erase ⟨i, q⟩)) := by
  refine ⟨hS, ?_, ⟨i, q⟩, hq, ⟨i, p⟩, hp, rfl⟩
  have hnew (x : Vertex length) (hx : x ∈ S.erase ⟨i, q⟩) :
      ¬ G.Adj ⟨i, p⟩ x := by
    intro hadj
    rcases hchain i p q hpq x hadj with he | ha
    · exact Finset.ne_of_mem_erase hx he
    · exact hS hq (Finset.mem_of_mem_erase hx) (Ne.symm (Finset.ne_of_mem_erase hx)) ha
  intro x hx y hy hxy ha
  change x ∈ insert ⟨i, p⟩ (S.erase ⟨i, q⟩) at hx
  change y ∈ insert ⟨i, p⟩ (S.erase ⟨i, q⟩) at hy
  rcases Finset.mem_insert.mp hx with rfl | hx
  · rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hxy rfl
    · exact hnew y hy ha
  · rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hnew x hx ha.symm
    · exact hS (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy ha

theorem swap_earlier_occupancy (S : Finset (Vertex length)) {i : ι} {p q : Fin (length i)}
    (hq : (⟨i, q⟩ : Vertex length) ∈ S) (hp : (⟨i, p⟩ : Vertex length) ∉ S) (j : ι) :
    occupancy (insert ⟨i, p⟩ (S.erase ⟨i, q⟩)) j = occupancy S j := by
  unfold occupancy
  rw [Finset.filter_insert, Finset.filter_erase]
  by_cases hij : i = j
  · simp only [hij, if_true]
    have hmem : (⟨i, q⟩ : Vertex length) ∈ S.filter (fun v => v.1 = j) :=
      Finset.mem_filter.mpr ⟨hq, hij⟩
    have hn : (⟨i, p⟩ : Vertex length) ∉ (S.filter (fun v => v.1 = j)).erase ⟨i, q⟩ :=
      fun h => hp (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
    rw [Finset.card_insert_of_notMem hn, Finset.card_erase_add_one hmem]
  · simp only [hij, if_false]
    rw [Finset.erase_eq_of_notMem]
    exact fun h => hij (Finset.mem_filter.mp h).2

theorem normalize {G : SimpleGraph (Vertex length)} (hchain : OrderedChains G)
    (S : Finset (Vertex length)) (hS : G.IsIndepSet (↑S : Set (Vertex length))) :
    ∃ T : Finset (Vertex length), G.IsIndepSet (↑T : Set (Vertex length)) ∧ Downward T ∧
      (∀ i, occupancy T i = occupancy S i) ∧ T.card = S.card ∧ ReflTransGen (Jump G) S T := by
  suffices h : ∀ m : ℕ, ∀ S : Finset (Vertex length), weight S = m →
      G.IsIndepSet (↑S : Set (Vertex length)) →
      ∃ T : Finset (Vertex length), G.IsIndepSet (↑T : Set (Vertex length)) ∧ Downward T ∧
        (∀ i, occupancy T i = occupancy S i) ∧ T.card = S.card ∧ ReflTransGen (Jump G) S T
    from h (weight S) S rfl hS
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro U hU hI
    by_cases hdown : Downward U
    · exact ⟨U, hI, hdown, fun _ => rfl, rfl, .refl⟩
    · unfold Downward at hdown
      push Not at hdown
      obtain ⟨i, p, q, hpq, hq, hp⟩ := hdown
      let V := insert (⟨i, p⟩ : Vertex length) (U.erase ⟨i, q⟩)
      have hj : Jump G U V := swap_earlier hchain hI hpq hq hp
      have hval : p.val < q.val := by
        apply lt_of_le_of_ne hpq
        intro he
        subst q
        exact hp hq
      have hless : weight V < weight U := by
        have he : (⟨i, p⟩ : Vertex length) ∉ U.erase ⟨i, q⟩ :=
          fun hv => hp (Finset.mem_of_mem_erase hv)
        unfold weight
        rw [show V = insert (⟨i, p⟩ : Vertex length) (U.erase ⟨i, q⟩) from rfl,
          Finset.sum_insert he, ← Finset.sum_erase_add _ _ hq]
        change p.val + _ < _ + q.val
        omega
      obtain ⟨T, ht, hd, hc, hcard, hroute⟩ := ih (weight V) (hU ▸ hless) V rfl hj.2.1
      exact ⟨T, ht, hd, fun j => (hc j).trans (swap_earlier_occupancy U hq hp j),
        hcard.trans (jump_card hj), (ReflTransGen.single hj).trans hroute⟩

theorem downward_is_prefix (S : Finset (Vertex length)) (hS : Downward S) (v : Vertex length) :
    v ∈ S ↔ v.2.val < occupancy S v.1 := by
  let slice := {p : Fin (length v.1) | (⟨v.1, p⟩ : Vertex length) ∈ S}
  have hl : IsLowerSet slice := fun _ _ h hp => hS v.1 _ _ h hp
  let fromSlice (p : Fin (length v.1)) : Vertex length := ⟨v.1, p⟩
  have hinj : Injective fromSlice := by
    intro p q h
    exact Fin.ext (congrArg (fun x : Vertex length => x.2.val) h)
  have cardOf (T : Finset (Fin (length v.1)))
      (hT : ∀ p, p ∈ T ↔ p ∈ slice) : occupancy S v.1 = T.card := by
    unfold occupancy
    have he : S.filter (fun w => w.1 = v.1) = T.map ⟨fromSlice, hinj⟩ := by
      ext w
      constructor
      · intro hw
        obtain ⟨hs, hfst⟩ := Finset.mem_filter.mp hw
        obtain ⟨j, p⟩ := w
        change j = v.1 at hfst
        subst j
        exact Finset.mem_map.mpr ⟨p, (hT p).mpr hs, rfl⟩
      · intro hw
        obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hw
        exact Finset.mem_filter.mpr ⟨(hT p).mp hp, rfl⟩
    rw [he, Finset.card_map]
  rcases hl.eq_univ_or_Iio with he | ⟨p, he⟩
  · have ht := cardOf Finset.univ (fun q => by simp [he])
    rw [ht, Finset.card_univ, Fintype.card_fin]
    exact iff_of_true (show v.2 ∈ slice from he.symm ▸ Set.mem_univ _) v.2.isLt
  · have ht := cardOf (Finset.Iio p) (fun q => by simp [he])
    rw [ht, Fin.card_Iio]
    change v.2 ∈ slice ↔ v.2 < p
    rw [he]
    rfl

theorem normalize_to_prefix {G : SimpleGraph (Vertex length)} (hchain : OrderedChains G)
    (S : Finset (Vertex length)) (hS : G.IsIndepSet (↑S : Set (Vertex length))) :
    ∃ T : Finset (Vertex length), (∀ v : Vertex length, v ∈ T ↔ v.2.val < occupancy S v.1) ∧
      G.IsIndepSet (↑T : Set (Vertex length)) ∧ T.card = S.card ∧
        ReflTransGen (Jump G) S T := by
  obtain ⟨T, hI, hD, hO, hcard, hroute⟩ := normalize hchain S hS
  exact ⟨T, fun v => (downward_is_prefix T hD v).trans (by rw [hO]), hI, hcard, hroute⟩

theorem jump_not_slide_same_prefix :
    let length : Unit → ℕ := fun _ => 2
    let G : SimpleGraph (Vertex length) := ⊥
    let S : Finset (Vertex length) := {⟨(), 0⟩}
    let T : Finset (Vertex length) := {⟨(), 1⟩}
    OrderedChains G ∧ occupancy S () = occupancy T () ∧ Jump G S T ∧
      ¬ ReflTransGen (Slide G) S T := by
  intro length G S T
  have hind (U : Finset (Vertex length)) : G.IsIndepSet (↑U : Set (Vertex length)) :=
    fun _ _ _ _ _ h => h
  have hn : (⟨(), 1⟩ : Vertex length) ∉ S := by
    intro h
    have he : (⟨(), 1⟩ : Vertex length) = ⟨(), 0⟩ := Finset.mem_singleton.mp h
    have hval : 1 = 0 := congrArg (fun v : Vertex length => v.2.val) he
    omega
  refine ⟨fun _ _ _ _ _ h => False.elim h, ?_, ⟨hind S, hind T, ⟨(), 0⟩, ?_,
    ⟨(), 1⟩, hn, ?_⟩, ?_⟩
  · simp [occupancy, S, T]
  · exact Finset.mem_singleton_self _
  · simp [S, T]
  · intro h
    have noMove {U V : Finset (Vertex length)} (hstep : Slide G U V) : U = V := by
      obtain ⟨_, _, _, _, _, _, hadj, _⟩ := hstep
      exact False.elim hadj
    have h' : ReflTransGen (fun U V : Finset (Vertex length) => U = V) S T :=
      ReflTransGen.mono (r := Slide G) (p := fun U V => U = V)
        (fun _ _ hstep => noMove hstep) S T h
    have he : S = T := by
      have eqPath {U V : Finset (Vertex length)}
          (p : ReflTransGen (fun X Y : Finset (Vertex length) => X = Y) U V) : U = V := by
        induction p with
        | refl => rfl
        | tail _ hstep ih => exact ih.trans hstep
      exact eqPath h'
    exact hn (he.symm ▸ (Finset.mem_singleton_self _ : (⟨(), 1⟩ : Vertex length) ∈ T))

end VicinalCapacity
