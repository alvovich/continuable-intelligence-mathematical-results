import ArborescencePacking.Statement

/-!
# The definitions agree with their usual reformulations

Reachability form of an arborescence, the cut condition of a packing, the exchange graph as a
simple graph, the trivial lower bound, and the relation between the two root conventions.
-/

set_option autoImplicit false

namespace ArborescencePacking

open Finset Relation

namespace Multidigraph

variable {V A : Type*} (D : Multidigraph V A)

/-- A height function that increases along the arcs of `F` certifies acyclicity. -/
theorem acyclic_of_height {F : Finset A} (h : V → ℕ)
    (hh : ∀ a ∈ F, h (D.tail a) < h (D.head a)) : D.Acyclic F := by
  have lt : ∀ {u v}, TransGen (D.Step F) u v → h u < h v := by
    intro u v p
    induction p with
    | single e => obtain ⟨a, ha, rfl, rfl⟩ := e; exact hh a ha
    | tail _ e ih => obtain ⟨a, ha, rfl, rfl⟩ := e; exact ih.trans (hh a ha)
  exact fun v p => (lt p).false

/-- No loop lies in an acyclic arc set. -/
theorem no_loop {F : Finset A} (hF : D.Acyclic F) {a : A} (ha : a ∈ F) :
    D.tail a ≠ D.head a :=
  fun e => hF (D.head a) (.single ⟨a, ha, e, rfl⟩)

variable [DecidableEq V]

theorem exists_arc_of_indegree_one {F : Finset A} {v : V} (h : D.indegree F v = 1) :
    ∃ a ∈ F, D.head a = v := by
  obtain ⟨a, ha⟩ := card_eq_one.mp h
  have : a ∈ F.filter fun a => D.head a = v := by simp [ha]
  exact ⟨a, (mem_filter.mp this).1, (mem_filter.mp this).2⟩

theorem arc_unique {F : Finset A} {v : V} (h : D.indegree F v ≤ 1) {a b : A}
    (ha : a ∈ F) (hb : b ∈ F) (hva : D.head a = v) (hvb : D.head b = v) : a = b :=
  card_le_one.mp h a (mem_filter.mpr ⟨ha, hva⟩) b (mem_filter.mpr ⟨hb, hvb⟩)

theorem head_ne_root {F : Finset A} {r : V} (h : D.IsArborescence r F) {a : A} (ha : a ∈ F) :
    D.head a ≠ r := by
  intro e
  have h0 := h.2 r
  rw [if_pos rfl, indegree, card_eq_zero] at h0
  have : a ∈ F.filter fun a => D.head a = r := mem_filter.mpr ⟨ha, e⟩
  simp [h0] at this

/-- An `r`-arborescence reaches every vertex from `r`: it spans. -/
theorem IsArborescence.reaches [Finite V] {D : Multidigraph V A} {F : Finset A} {r : V}
    (h : D.IsArborescence r F) (v : V) : ReflTransGen (D.Step F) r v := by
  have : IsTrans V (TransGen (D.Step F)) := ⟨fun _ _ _ => TransGen.trans⟩
  have : Std.Irrefl (TransGen (D.Step F)) := ⟨h.1⟩
  have wf : WellFounded (TransGen (D.Step F)) := Finite.wellFounded_of_trans_of_irrefl _
  induction v using wf.induction with
  | _ v ih =>
    by_cases hv : v = r
    · exact hv ▸ .refl
    · obtain ⟨a, ha, rfl⟩ := D.exists_arc_of_indegree_one (by rw [h.2, if_neg hv])
      have e : D.Step F (D.tail a) (D.head a) := ⟨a, ha, rfl, rfl⟩
      exact (ih _ (.single e)).tail e

/-- The definition of Section 2 is the indegree and reachability definition. -/
theorem isArborescence_iff_reaches [Finite V] {F : Finset A} {r : V} :
    D.IsArborescence r F ↔
      (∀ v, D.indegree F v = if v = r then 0 else 1) ∧ ∀ v, ReflTransGen (D.Step F) r v := by
  refine ⟨fun h => ⟨h.2, h.reaches⟩, fun ⟨hdeg, hreach⟩ => ⟨?_, hdeg⟩⟩
  have le (v : V) : D.indegree F v ≤ 1 := by rw [hdeg]; split_ifs <;> omega
  -- the predecessor of a cycle vertex is a cycle vertex
  have back : ∀ u v, D.Step F u v → TransGen (D.Step F) v v → TransGen (D.Step F) u u := by
    rintro u v ⟨a, ha, rfl, rfl⟩ p
    obtain ⟨w, pw, b, hb, rfl, hbv⟩ := TransGen.tail'_iff.mp p
    obtain rfl := D.arc_unique (le (D.head a)) ha hb rfl hbv
    exact TransGen.head' ⟨a, ha, rfl, rfl⟩ pw
  have noroot : ¬ TransGen (D.Step F) r r := by
    intro p
    obtain ⟨w, _, a, ha, rfl, har⟩ := TransGen.tail'_iff.mp p
    have h0 := hdeg r
    rw [if_pos rfl, indegree, card_eq_zero] at h0
    have : a ∈ F.filter fun a => D.head a = r := mem_filter.mpr ⟨ha, har⟩
    simp [h0] at this
  intro v pv
  have key : ∀ w, ReflTransGen (D.Step F) r w → ¬ TransGen (D.Step F) w w := by
    intro w p
    induction p with
    | refl => exact noroot
    | tail _ e ih => exact fun q => ih (back _ _ e q)
  exact key v (hreach v) pv

variable [DecidableEq A]

/-- Indegrees of a state with the fixed root. -/
theorem rooted_indegree {k : ℕ} {r : V} {S : Finset A} (hS : S ∈ D.rootedFamily k r) (v : V) :
    D.indegree S v = if v = r then 0 else k := by
  obtain ⟨P, hd, rfl, hP⟩ := hS
  rw [indegree, filter_biUnion, card_biUnion fun i _ j _ hij =>
    disjoint_filter_filter (hd i j hij)]
  have : ∀ i ∈ (univ : Finset (Fin k)),
      ((P i).filter fun a => D.head a = v).card = if v = r then 0 else 1 :=
    fun i _ => (hP i).2 v
  rw [sum_congr rfl this]
  split_ifs <;> simp

/-- All states with the same root and the same `k` have the same cardinality. -/
theorem rooted_card [Fintype V] {k : ℕ} {r : V} {S : Finset A} (hS : S ∈ D.rootedFamily k r) :
    S.card = k * (Fintype.card V - 1) := by
  rw [card_eq_sum_card_fiberwise (f := D.head) (t := univ) fun a _ => by simp]
  have : ∀ v ∈ (univ : Finset V), (S.filter fun a => D.head a = v).card = if v = r then 0 else k :=
    fun v _ => D.rooted_indegree hS v
  rw [sum_congr rfl this, sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_comm,
    filter_ne' univ r, card_erase_of_mem (mem_univ r), card_univ]

/-- The necessary half of the cut criterion (Theorem 2.1): at least `k` arcs of a state enter every
nonempty vertex set that avoids the root. -/
theorem rooted_cut [Finite V] {k : ℕ} {r : V} {S : Finset A} (hS : S ∈ D.rootedFamily k r)
    {X : Finset V} (hX : X.Nonempty) (hr : r ∉ X) :
    k ≤ (S.filter fun a => D.tail a ∉ X ∧ D.head a ∈ X).card := by
  obtain ⟨P, hd, rfl, hP⟩ := hS
  rw [filter_biUnion, card_biUnion fun i _ j _ hij => disjoint_filter_filter (hd i j hij)]
  have one (i : Fin k) : 1 ≤ ((P i).filter fun a => D.tail a ∉ X ∧ D.head a ∈ X).card := by
    obtain ⟨x, hx⟩ := hX
    have key : ∀ w, ReflTransGen (D.Step (P i)) r w → w ∈ X →
        ∃ a ∈ P i, D.tail a ∉ X ∧ D.head a ∈ X := by
      intro w p
      induction p with
      | refl => exact fun h => (hr h).elim
      | tail _ e ih =>
        obtain ⟨a, ha, rfl, rfl⟩ := e
        intro hw
        by_cases ht : D.tail a ∈ X
        · exact ih ht
        · exact ⟨a, ha, ht, hw⟩
    obtain ⟨a, ha, h⟩ := key x ((hP i).reaches x) hx
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, h⟩⟩
  calc k = ∑ _i : Fin k, 1 := by simp
    _ ≤ _ := sum_le_sum fun i _ => one i

/-! ### The two root conventions -/

/-- `F_{k,r}` is contained in `F_k`. -/
theorem rooted_subset_free (k : ℕ) (r : V) : D.rootedFamily k r ⊆ D.freeFamily k :=
  fun _ ⟨P, hd, hu, hP⟩ => ⟨P, hd, hu, fun i => ⟨r, hP i⟩⟩

/-- Replace every arc entering `r` by a loop at `r`. This removes those arcs from use and keeps
the arc identifiers. -/
def closeRoot (r : V) : Multidigraph V A where
  tail a := if D.head a = r then r else D.tail a
  head := D.head

omit [DecidableEq A] in
theorem closeRoot_step {r : V} {F : Finset A} (h : ∀ a ∈ F, D.head a ≠ r) :
    (D.closeRoot r).Step F = D.Step F := by
  ext u v
  constructor
  · rintro ⟨a, ha, ht, hv⟩
    have ht' : (if D.head a = r then r else D.tail a) = u := ht
    rw [if_neg (h a ha)] at ht'
    exact ⟨a, ha, ht', hv⟩
  · rintro ⟨a, ha, ht, hv⟩
    refine ⟨a, ha, ?_, hv⟩
    change (if D.head a = r then r else D.tail a) = u
    rw [if_neg (h a ha), ht]

omit [DecidableEq A] in
theorem closeRoot_isArborescence {r : V} {F : Finset A} :
    (D.closeRoot r).IsArborescence r F ↔ D.IsArborescence r F := by
  constructor
  · intro h
    have hn : ∀ a ∈ F, D.head a ≠ r := fun a ha => (D.closeRoot r).head_ne_root h ha
    exact ⟨fun v p => h.1 v (by rwa [D.closeRoot_step hn]), h.2⟩
  · intro h
    have hn : ∀ a ∈ F, D.head a ≠ r := fun a ha => D.head_ne_root h ha
    exact ⟨fun v p => h.1 v (by rwa [D.closeRoot_step hn] at p), h.2⟩

omit [DecidableEq A] in
theorem closeRoot_root {r s : V} {F : Finset A} (h : (D.closeRoot r).IsArborescence s F) :
    s = r := by
  by_contra hne
  have h1 := h.2 r
  rw [if_neg (Ne.symm hne)] at h1
  obtain ⟨a, ha, har⟩ := (D.closeRoot r).exists_arc_of_indegree_one h1
  refine (D.closeRoot r).no_loop h.1 ha ?_
  change (if D.head a = r then r else D.tail a) = D.head a
  have har' : D.head a = r := har
  rw [if_pos har', har']

theorem closeRoot_rootedFamily (k : ℕ) (r : V) :
    (D.closeRoot r).rootedFamily k r = D.rootedFamily k r := by
  simp only [rootedFamily, closeRoot_isArborescence]

/-- The fixed-root family of any digraph is the free-root family of a digraph. -/
theorem closeRoot_freeFamily (k : ℕ) (r : V) :
    (D.closeRoot r).freeFamily k = D.rootedFamily k r := by
  rw [← D.closeRoot_rootedFamily k r]
  refine Set.Subset.antisymm ?_ ((D.closeRoot r).rooted_subset_free k r)
  rintro _ ⟨P, hd, hu, hP⟩
  refine ⟨P, hd, hu, fun i => ?_⟩
  obtain ⟨s, hs⟩ := hP i
  exact D.closeRoot_root hs ▸ hs

end Multidigraph

/-- Every value attained with a fixed root is attained with free roots. -/
theorem Attained.free {k p n : ℕ} (h : Attained k p n) : AttainedFree k p n := by
  obtain ⟨V, A, hV, hA, dV, dA, D, r, S, hS, T, hT, hp, hdist⟩ := h
  rw [← D.closeRoot_freeFamily k r] at hS hT hdist
  exact ⟨V, A, hV, hA, dV, dA, D.closeRoot r, S, hS, T, hT, hp, hdist⟩

/-- Every uniform bound for free roots is a uniform bound for a fixed root. -/
theorem WithinFree.rooted {k p n : ℕ} (h : WithinFree k p n) : Within k p n := by
  intro V A _ _ _ _ D r S hS T hT hp
  rw [← D.closeRoot_freeFamily k r] at hS hT ⊢
  exact h V A (D.closeRoot r) S hS T hT hp

section Sequences

variable {A : Type*} [DecidableEq A] {𝓕 : Set (Finset A)} {S T : Finset A} {l : ℕ}

theorem Exchange.symm (h : Exchange S T) : Exchange T S := And.symm h

theorem not_exchange_self (S : Finset A) : ¬ Exchange S S := by simp [Exchange]

theorem hasSequence_zero : HasSequence 𝓕 S T 0 ↔ S ∈ 𝓕 ∧ S = T := by
  constructor
  · rintro ⟨t, h0, hl, hF, -⟩
    exact ⟨h0 ▸ hF 0, h0.symm.trans hl⟩
  · rintro ⟨hS, rfl⟩
    exact ⟨fun _ => S, rfl, rfl, fun _ => hS, fun i => i.elim0⟩

/-- A sequence of length `l + 1` is one exchange followed by a sequence of length `l`. -/
theorem hasSequence_succ : HasSequence 𝓕 S T (l + 1) ↔
    S ∈ 𝓕 ∧ ∃ U, Exchange S U ∧ HasSequence 𝓕 U T l := by
  constructor
  · rintro ⟨t, h0, hl, hF, hE⟩
    refine ⟨h0 ▸ hF 0, t 1, ?_, fun i => t i.succ, rfl, ?_, fun i => hF _, fun i => ?_⟩
    · have := hE 0
      rwa [Fin.castSucc_zero, h0] at this
    · rw [← hl, ← Fin.succ_last]
    · simpa [Fin.castSucc_succ] using hE i.succ
  · rintro ⟨hS, U, hSU, t, h0, hl, hF, hE⟩
    refine ⟨Fin.cons S t, rfl, ?_, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ, hl]
    · exact Fin.cases hS fun i => by simpa using hF i
    · refine Fin.cases ?_ fun i => ?_
      · simpa [h0] using hSU
      · simpa [← Fin.succ_castSucc] using hE i

/-- The exchange graph on a family of arc sets. -/
def exchangeGraph (𝓕 : Set (Finset A)) : SimpleGraph 𝓕 where
  Adj S T := Exchange S.1 T.1
  symm := ⟨fun _ _ => Exchange.symm⟩
  loopless := ⟨fun S => not_exchange_self S.1⟩

/-- Reconfiguration sequences are walks in the exchange graph. -/
theorem hasSequence_iff_walk (S T : 𝓕) :
    HasSequence 𝓕 S T l ↔ ∃ w : (exchangeGraph 𝓕).Walk S T, w.length = l := by
  induction l generalizing S with
  | zero =>
    rw [hasSequence_zero]
    constructor
    · rintro ⟨_, h⟩
      obtain rfl := Subtype.ext h
      exact ⟨.nil, rfl⟩
    · rintro ⟨w, hw⟩
      exact ⟨S.2, congrArg _ (SimpleGraph.Walk.eq_of_length_eq_zero hw)⟩
  | succ l ih =>
    rw [hasSequence_succ]
    constructor
    · rintro ⟨_, U, hSU, hU⟩
      have hUF : U ∈ 𝓕 := by obtain ⟨t, h0, _, hF, _⟩ := hU; exact h0 ▸ hF 0
      obtain ⟨w, hw⟩ := (ih ⟨U, hUF⟩).mp hU
      have hadj : (exchangeGraph 𝓕).Adj S ⟨U, hUF⟩ := hSU
      exact ⟨.cons hadj w, by simp [hw]⟩
    · rintro ⟨w, hw⟩
      cases w with
      | nil => simp at hw
      | @cons _ U _ hadj w =>
        exact ⟨S.2, U.1, hadj, (ih U).mpr ⟨w, by simpa using hw⟩⟩

/-- The distance is the distance of mathlib in the exchange graph of a connected pair. -/
theorem isDistance_iff_dist (S T : 𝓕) (n : ℕ) :
    IsDistance 𝓕 S T n ↔ (exchangeGraph 𝓕).Reachable S T ∧ (exchangeGraph 𝓕).dist S T = n := by
  constructor
  · rintro ⟨h, hmin⟩
    obtain ⟨w, hw⟩ := (hasSequence_iff_walk S T).mp h
    refine ⟨w.reachable, le_antisymm (hw ▸ SimpleGraph.dist_le w) ?_⟩
    obtain ⟨w', hw'⟩ := w.reachable.exists_walk_length_eq_dist
    exact hmin ((hasSequence_iff_walk S T).mpr ⟨w', hw'⟩)
  · rintro ⟨hr, rfl⟩
    refine ⟨(hasSequence_iff_walk S T).mpr hr.exists_walk_length_eq_dist, fun l hl => ?_⟩
    obtain ⟨w, rfl⟩ := (hasSequence_iff_walk S T).mp hl
    exact SimpleGraph.dist_le w

/-- The trivial lower bound: at least `|S \ T|` exchanges. -/
theorem HasSequence.card_sdiff_le (h : HasSequence 𝓕 S T l) : (S \ T).card ≤ l := by
  induction l generalizing S with
  | zero =>
    obtain ⟨_, rfl⟩ := hasSequence_zero.mp h
    simp
  | succ l ih =>
    obtain ⟨_, U, hSU, hU⟩ := hasSequence_succ.mp h
    have hsub : S \ T ⊆ (S \ U) ∪ (U \ T) := by
      intro a
      simp only [mem_sdiff, mem_union]
      tauto
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := ih hU
    have h3 := hSU.1
    omega

/-- One exchange is a deletion and an insertion. -/
theorem exchange_iff_erase_insert :
    Exchange S T ↔ ∃ a ∈ S, ∃ e ∉ S, T = insert e (S.erase a) := by
  constructor
  · rintro ⟨hs, ht⟩
    obtain ⟨a, ha⟩ := card_eq_one.mp hs
    obtain ⟨e, he⟩ := card_eq_one.mp ht
    have haa : a ∈ S \ T := by simp [ha]
    have hee : e ∈ T \ S := by simp [he]
    refine ⟨a, (mem_sdiff.mp haa).1, e, (mem_sdiff.mp hee).2, ?_⟩
    ext d
    simp only [mem_insert, mem_erase]
    constructor
    · intro hd
      by_cases hdS : d ∈ S
      · exact Or.inr ⟨fun h => (mem_sdiff.mp haa).2 (h ▸ hd), hdS⟩
      · have : d ∈ T \ S := mem_sdiff.mpr ⟨hd, hdS⟩
        exact Or.inl (by simpa [he] using this)
    · rintro (rfl | ⟨hne, hdS⟩)
      · exact (mem_sdiff.mp hee).1
      · by_contra hd
        have : d ∈ S \ T := mem_sdiff.mpr ⟨hdS, hd⟩
        exact hne (by simpa [ha] using this)
  · rintro ⟨a, ha, e, he, rfl⟩
    have hae : a ≠ e := fun h => he (h ▸ ha)
    have hS : S \ insert e (S.erase a) = {a} := by
      ext d
      simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
      by_cases hd : d = a
      · subst d
        simp [ha, hae]
      · simp [hd]
        tauto
    have hT : insert e (S.erase a) \ S = {e} := by
      ext d
      simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
      by_cases hd : d = e
      · subst d
        simp [he]
      · simp [hd]
    simp [Exchange, hS, hT]

/-- The middle set of a two-exchange route between sets at difference two deletes an arc of `S \ T`
and inserts an arc of `T \ S`. -/
theorem middle_of_two {U : Finset A} (hST : 1 < (S \ T).card) (hTS : 1 < (T \ S).card)
    (h₁ : Exchange S U) (h₂ : Exchange U T) :
    ∃ a ∈ S \ T, ∃ e ∈ T \ S, U = insert e (S.erase a) := by
  obtain ⟨a, ha, e, he, rfl⟩ := exchange_iff_erase_insert.mp h₁
  refine ⟨a, mem_sdiff.mpr ⟨ha, fun haT => ?_⟩, e, mem_sdiff.mpr ⟨?_, he⟩, rfl⟩
  · have hsub : S \ T ⊆ insert e (S.erase a) \ T := by
      intro d hd
      obtain ⟨hdS, hdT⟩ := mem_sdiff.mp hd
      have hda : d ≠ a := fun h => hdT (h ▸ haT)
      exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hda, hdS⟩), hdT⟩
    have := card_le_card hsub
    have := h₂.1
    omega
  · by_contra heT
    have hsub : T \ S ⊆ T \ insert e (S.erase a) := by
      intro d hd
      obtain ⟨hdT, hdS⟩ := mem_sdiff.mp hd
      refine mem_sdiff.mpr ⟨hdT, fun hm => ?_⟩
      rcases mem_insert.mp hm with rfl | hm
      · exact heT hdT
      · exact hdS (mem_of_mem_erase hm)
    have := card_le_card hsub
    have := h₂.2
    omega

end Sequences

end ArborescencePacking
