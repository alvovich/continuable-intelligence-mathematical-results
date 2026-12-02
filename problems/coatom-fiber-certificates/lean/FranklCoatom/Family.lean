import FranklCoatom.Counting

/-! # Coatom-fiber families and their exact frequencies -/

namespace FranklCoatom

open Finset
open scoped BigOperators

/-- Labels for the nonempty fibers. `none` labels the empty outside set;
`some none` labels the full outside set; `some (some j)` labels its `j`-th coatom. -/
abbrev FiberLabel (m : ℕ) := Option (Option (Fin m))

/-- The outside part associated with a fiber label. -/
def outside {m : ℕ} : FiberLabel m → Finset (Fin m)
  | none => ∅
  | some none => univ
  | some (some j) => univ.erase j

/-- Outside parts identify their labels as soon as there are two tags. -/
theorem outside_injective {m : ℕ} (two_le : 2 ≤ m) : Function.Injective (outside (m := m)) := by
  intro a b equal
  have hcard := congrArg Finset.card equal
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => cases b <;> simp [outside, card_erase_of_mem] at hcard <;> omega
  | some a =>
    cases b with
    | none => cases a <;> simp [outside, card_erase_of_mem] at hcard <;> omega
    | some b =>
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some j =>
          have h := congrArg (fun s : Finset (Fin m) ↦ j ∈ s) equal
          simp [outside] at h
      | some i =>
        cases b with
        | none =>
          have h := congrArg (fun s : Finset (Fin m) ↦ i ∈ s) equal
          simp [outside] at h
        | some j =>
          have h := congrArg (fun s : Finset (Fin m) ↦ i ∈ s) equal
          exact congrArg (some ∘ some) (by simpa [outside] using h : i = j)

/-- The core sets in a single fiber. -/
def coreSets {n m : ℕ} (blocks : Fin m → Finset (Fin n)) :
    FiberLabel m → Finset (Finset (Fin n))
  | none => {∅, univ}
  | some none => univ
  | some (some j) => {∅, blocks j, univ}

/-- The actual sets in a fiber use the disjoint union of outside and core points. -/
def fiberEmbedding {n m : ℕ} (tag : FiberLabel m) :
    Finset (Fin n) ↪ Finset (Fin m ⊕ Fin n) where
  toFun core := (outside tag).disjSum core
  inj' := by
    intro s t equal
    simpa using congrArg Finset.toRight equal

@[simp] theorem fiberEmbedding_apply {n m : ℕ} (tag : FiberLabel m) (core : Finset (Fin n)) :
    fiberEmbedding tag core = (outside tag).disjSum core := rfl

/-- The coatom-fiber construction, as a finite family of distinct sets. -/
def family {n m : ℕ} (blocks : Fin m → Finset (Fin n)) : Finset (Finset (Fin m ⊕ Fin n)) :=
  univ.biUnion fun tag : FiberLabel m ↦ (coreSets blocks tag).map (fiberEmbedding tag)

/-- The base, coatom, and full fibers are disjoint. -/
theorem fibers_disjoint {n m : ℕ} (two_le : 2 ≤ m) (blocks : Fin m → Finset (Fin n)) :
    (↑(univ : Finset (FiberLabel m)) : Set (FiberLabel m)).PairwiseDisjoint
      (fun tag ↦ (coreSets blocks tag).map (fiberEmbedding tag)) := by
  intro a _ b _ distinct
  rw [Function.onFun, disjoint_left]
  intro s ha hb
  obtain ⟨u, _, rfl⟩ := mem_map.mp ha
  obtain ⟨v, _, equal⟩ := mem_map.mp hb
  have h : outside b = outside a := by
    simpa using congrArg Finset.toLeft equal
  exact distinct ((outside_injective two_le h).symm)

/-- The normalized seed is present in the base fiber. -/
theorem seed_mem {n m : ℕ} (blocks : Fin m → Finset (Fin n)) :
    ∅ ∈ family blocks ∧ (∅ : Finset (Fin m)).disjSum univ ∈ family blocks := by
  constructor
  · exact mem_biUnion.mpr ⟨none, mem_univ _, mem_map.mpr ⟨∅, by simp [coreSets], by
      ext x
      cases x <;> simp [fiberEmbedding, outside]⟩⟩
  · exact mem_biUnion.mpr ⟨none, mem_univ _, mem_map.mpr ⟨univ, by simp [coreSets], rfl⟩⟩

/-- Core parts form a chain within a base or coatom fiber. -/
theorem core_union_self {n m : ℕ} (blocks : Fin m → Finset (Fin n)) (tag : FiberLabel m)
    {s t : Finset (Fin n)} (hs : s ∈ coreSets blocks tag) (ht : t ∈ coreSets blocks tag) :
    s ∪ t ∈ coreSets blocks tag := by
  cases tag with
  | none =>
    simp only [coreSets, mem_insert, mem_singleton] at hs ht ⊢
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
  | some tag =>
    cases tag with
    | none => exact mem_univ _
    | some j =>
      simp only [coreSets, mem_insert, mem_singleton] at hs ht ⊢
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp

/-- Union with either base core set preserves any occupied fiber. -/
theorem core_union_base {n m : ℕ} (blocks : Fin m → Finset (Fin n)) (tag : FiberLabel m)
    {s t : Finset (Fin n)} (hs : s ∈ coreSets blocks none) (ht : t ∈ coreSets blocks tag) :
    s ∪ t ∈ coreSets blocks tag := by
  simp only [coreSets, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl
  · simpa using ht
  · simp only [union_eq_left.mpr (subset_univ t)]
    cases tag with
    | none => simp [coreSets]
    | some tag => cases tag <;> simp [coreSets]

/-- Distinct outside coatoms have full union. -/
theorem outside_coatom_union {m : ℕ} {i j : Fin m} (distinct : i ≠ j) :
    outside (some (some i)) ∪ outside (some (some j)) = univ := by
  ext t
  simp only [outside, mem_union, mem_erase, mem_univ, and_true, iff_true]
  by_cases ht : t = i
  · exact Or.inr (ht ▸ distinct)
  · exact Or.inl ht

/-- Every union of two members belongs to the actual family. -/
theorem family_union_closed {n m : ℕ} (blocks : Fin m → Finset (Fin n))
    {s t : Finset (Fin m ⊕ Fin n)} (hs : s ∈ family blocks) (ht : t ∈ family blocks) :
    s ∪ t ∈ family blocks := by
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hs
  obtain ⟨b, _, hb⟩ := mem_biUnion.mp ht
  obtain ⟨u, hu, rfl⟩ := mem_map.mp ha
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hb
  have combine (c : FiberLabel m) (hc : outside a ∪ outside b = outside c)
      (huv : u ∪ v ∈ coreSets blocks c) :
      fiberEmbedding a u ∪ fiberEmbedding b v ∈ family blocks := by
    refine mem_biUnion.mpr ⟨c, mem_univ _, mem_map.mpr ⟨u ∪ v, huv, ?_⟩⟩
    ext x
    cases x with
    | inl i => simp only [fiberEmbedding_apply, inl_mem_disjSum, mem_union, ← hc]
    | inr j => simp
  cases a with
  | none => exact combine b (empty_union _) (core_union_base blocks b hu hv)
  | some a =>
    cases b with
    | none =>
      exact combine (some a) (union_empty _)
        (union_comm u v ▸ core_union_base blocks (some a) hv hu)
    | some b =>
      cases a with
      | none => exact combine (some none) (union_eq_left.mpr (subset_univ _)) (mem_univ _)
      | some i =>
        cases b with
        | none => exact combine (some none) (union_eq_right.mpr (subset_univ _)) (mem_univ _)
        | some j =>
          by_cases equal : i = j
          · subst j
            exact combine (some (some i)) (union_self _) (core_union_self blocks _ hu hv)
          · exact combine (some none) (outside_coatom_union equal) (mem_univ _)

/-- The fiber over an actual outside part is precisely its prescribed core family. -/
theorem mem_family_at_iff {n m : ℕ} (two_le : 2 ≤ m) (blocks : Fin m → Finset (Fin n))
    (tag : FiberLabel m) (core : Finset (Fin n)) :
    fiberEmbedding tag core ∈ family blocks ↔ core ∈ coreSets blocks tag := by
  constructor
  · intro mem
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp mem
    obtain ⟨u, hu, equal⟩ := mem_map.mp ha
    have h : outside a = outside tag := by
      simpa using congrArg Finset.toLeft equal
    have heq := outside_injective two_le h
    subst a
    exact (fiberEmbedding tag).injective equal ▸ hu
  · intro mem
    exact mem_biUnion.mpr ⟨tag, mem_univ _, mem_map.mpr ⟨core, mem, rfl⟩⟩

/-- Number of sets in the full powerset containing a point, expressed as a half count. -/
theorem twice_powerset_frequency {n : ℕ} (x : Fin n) :
    2 * ((univ : Finset (Finset (Fin n))).filter (fun s ↦ x ∈ s)).card = 2 ^ n := by
  classical
  let containing := (univ : Finset (Finset (Fin n))).filter (fun s ↦ x ∈ s)
  let avoiding := (univ : Finset (Finset (Fin n))).filter (fun s ↦ x ∉ s)
  let e : Finset (Fin n) ≃ Finset (Fin n) :=
    ⟨(·ᶜ), (·ᶜ), compl_compl, compl_compl⟩
  have equal : containing.card = avoiding.card := by
    apply card_equiv e
    intro s
    simp [containing, avoiding, e]
  have total : containing.card + avoiding.card = 2 ^ n := by
    simpa only [card_univ, Fintype.card_finset, Fintype.card_fin] using
      (card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin n)))) (fun s ↦ x ∈ s))
  change 2 * containing.card = 2 ^ n
  omega

/-- Blocks for which every coatom fiber has its three distinct members. -/
def ProperBlocks {n m : ℕ} (blocks : Fin m → Finset (Fin n)) : Prop :=
  ∀ j, (blocks j).Nonempty ∧ blocks j ≠ univ

/-- Each occupied coatom fiber has exactly three members. -/
theorem coatom_core_card {n m : ℕ} {blocks : Fin m → Finset (Fin n)}
    (proper : ProperBlocks blocks) (j : Fin m) : (coreSets blocks (some (some j))).card = 3 := by
  obtain ⟨hne, htop⟩ := proper j
  have nonempty_top : (univ : Finset (Fin n)).Nonempty := hne.mono (subset_univ _)
  unfold coreSets
  rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · exact notMem_singleton.mpr htop
  · simp [Ne.symm hne.ne_empty, Ne.symm nonempty_top.ne_empty]

/-- The exact number of distinct sets in the family. -/
theorem family_card {n m : ℕ} (n_pos : 0 < n) (two_le : 2 ≤ m)
    {blocks : Fin m → Finset (Fin n)} (proper : ProperBlocks blocks) :
    (family blocks).card = 2 + 3 * m + 2 ^ n := by
  have base : (∅ : Finset (Fin n)) ≠ univ := by
    intro equal
    have h := congrArg Finset.card equal
    simp at h
    omega
  unfold family
  rw [card_biUnion (fibers_disjoint two_le blocks)]
  simp only [card_map, Fintype.sum_option, coatom_core_card proper, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul]
  rw [show (coreSets blocks none).card = 2 by simp [coreSets, base, card_insert_of_notMem]]
  rw [show (coreSets blocks (some none)).card = 2 ^ n by simp [coreSets, Fintype.card_finset]]
  omega

/-- Point frequency in a family of actual subsets. -/
def frequency {α : Type*} [DecidableEq α] (members : Finset (Finset α)) (x : α) : ℕ :=
  (members.filter fun s ↦ x ∈ s).card

/-- The core frequency from each coatom fiber is one plus one when the block contains the point. -/
theorem coatom_core_frequency {n m : ℕ} {blocks : Fin m → Finset (Fin n)}
    (proper : ProperBlocks blocks) (j : Fin m) (x : Fin n) :
    frequency (coreSets blocks (some (some j))) x = 1 + if x ∈ blocks j then 1 else 0 := by
  have htop : x ∈ (univ : Finset (Fin n)) := mem_univ x
  unfold frequency coreSets
  rw [filter_insert, if_neg (notMem_empty x), filter_insert, filter_singleton, if_pos htop]
  by_cases hx : x ∈ blocks j
  · simp [hx, proper j |>.2, card_insert_of_notMem]
  · simp [hx]

/-- The exact doubled frequency of a core point. -/
theorem twice_core_frequency {n m : ℕ} (two_le : 2 ≤ m)
    {blocks : Fin m → Finset (Fin n)} (proper : ProperBlocks blocks) (x : Fin n) :
    2 * frequency (family blocks) (Sum.inr x) = 2 + 2 * m + 2 * degree blocks x + 2 ^ n := by
  let f := fun tag : FiberLabel m ↦ (coreSets blocks tag).map (fiberEmbedding tag)
  let keeps := fun s : Finset (Fin m ⊕ Fin n) ↦ Sum.inr x ∈ s
  have hd : (↑(univ : Finset (FiberLabel m)) : Set (FiberLabel m)).PairwiseDisjoint
      (fun tag ↦ (f tag).filter keeps) := by
    intro a ha b hb ne
    exact (fibers_disjoint two_le blocks ha hb ne).mono (filter_subset _ _) (filter_subset _ _)
  change 2 * ((univ.biUnion f).filter keeps).card = _
  rw [filter_biUnion, card_biUnion hd]
  have hfilter (tag : FiberLabel m) : ((f tag).filter keeps).card =
      frequency (coreSets blocks tag) x := by
    simp only [f, keeps, filter_map, card_map, Function.comp_def, fiberEmbedding_apply,
      inr_mem_disjSum, frequency]
  simp only [hfilter, Fintype.sum_option, coatom_core_frequency proper]
  have hbase : frequency (coreSets blocks none) x = 1 := by
    unfold frequency coreSets
    rw [filter_insert, if_neg (notMem_empty x), filter_singleton, if_pos (mem_univ x)]
    exact card_singleton _
  have hsum : (∑ j : Fin m, (1 + if x ∈ blocks j then 1 else 0)) = m + degree blocks x := by
    rw [sum_add_distrib]
    rw [show degree blocks x = ∑ j : Fin m, if x ∈ blocks j then 1 else 0 by
      simp only [degree, card_filter]]
    simp
  rw [hbase, hsum]
  have hfull : 2 * frequency (coreSets blocks (some none)) x = 2 ^ n :=
    twice_powerset_frequency x
  omega

/-- The coatom fibers missing one tag are the only coatom fibers that avoid that tag. -/
theorem tag_frequency {n m : ℕ} (two_le : 2 ≤ m)
    {blocks : Fin m → Finset (Fin n)} (proper : ProperBlocks blocks) (x : Fin m) :
    frequency (family blocks) (Sum.inl x) = 3 * (m - 1) + 2 ^ n := by
  let f := fun tag : FiberLabel m ↦ (coreSets blocks tag).map (fiberEmbedding tag)
  let keeps := fun s : Finset (Fin m ⊕ Fin n) ↦ Sum.inl x ∈ s
  have hd : (↑(univ : Finset (FiberLabel m)) : Set (FiberLabel m)).PairwiseDisjoint
      (fun tag ↦ (f tag).filter keeps) := by
    intro a ha b hb ne
    exact (fibers_disjoint two_le blocks ha hb ne).mono (filter_subset _ _) (filter_subset _ _)
  change ((univ.biUnion f).filter keeps).card = _
  rw [filter_biUnion, card_biUnion hd]
  have hfilter (tag : FiberLabel m) : ((f tag).filter keeps).card =
      if x ∈ outside tag then (coreSets blocks tag).card else 0 := by
    simp only [f, keeps, filter_map, card_map, Function.comp_def, fiberEmbedding_apply,
      inl_mem_disjSum]
    split_ifs with h <;> simp [h]
  have hfull : (coreSets blocks (some none)).card = 2 ^ n := by
    simp [coreSets, Fintype.card_finset]
  simp only [hfilter, Fintype.sum_option, outside, notMem_empty, ↓reduceIte,
    mem_univ, coatom_core_card proper, hfull, zero_add, mem_erase, and_true]
  rw [← sum_filter]
  have hfilter_eq : (univ.filter fun j : Fin m ↦ x ≠ j) = univ.erase x := by
    ext j
    simp [ne_comm]
  rw [hfilter_eq, sum_const, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin,
    smul_eq_mul]
  omega

/-- The core is strictly below half exactly when the incidence cap holds at every point. -/
theorem strict_core_iff {n m : ℕ} (n_pos : 0 < n) (two_le : 2 ≤ m)
    {blocks : Fin m → Finset (Fin n)} (proper : ProperBlocks blocks) :
    (∀ x : Fin n, 2 * frequency (family blocks) (Sum.inr x) < (family blocks).card) ↔
      ∀ x, degree blocks x ≤ (m - 1) / 2 := by
  simp only [family_card n_pos two_le proper, twice_core_frequency two_le proper]
  constructor <;> intro h x <;> specialize h x <;> omega

/-- Every outside tag reaches at least half of the actual family's sets. -/
theorem tag_abundant {n m : ℕ} (n_pos : 0 < n) (two_le : 2 ≤ m)
    {blocks : Fin m → Finset (Fin n)} (proper : ProperBlocks blocks) (x : Fin m) :
    (family blocks).card ≤ 2 * frequency (family blocks) (Sum.inl x) := by
  rw [family_card n_pos two_le proper, tag_frequency two_le proper]
  have power : 2 ≤ (2 : ℕ) ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) n_pos)
  omega

end FranklCoatom
