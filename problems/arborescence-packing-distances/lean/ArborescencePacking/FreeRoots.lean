import ArborescencePacking.GeneralK

/-!
# Free roots

The families `F_k` and `F_{k,r}` are connected by adding a root with the missing indegrees
(Section 5 of the source). Every bound proved for a fixed root by `exists_sequence_k` holds for
free roots.
-/

set_option autoImplicit false

namespace ArborescencePacking

open Finset Relation

namespace Multidigraph

variable {V A : Type*}

/-- The digraph with an added root `none` and `n v` arcs from it to `v`. -/
def addRoot (D : Multidigraph V A) (n : V → ℕ) : Multidigraph (Option V) (A ⊕ Σ v, Fin (n v)) where
  tail := Sum.elim (fun a => some (D.tail a)) fun _ => none
  head := Sum.elim (fun a => some (D.head a)) fun q => some q.1

variable [DecidableEq V] [DecidableEq A] {D : Multidigraph V A} {n : V → ℕ} {k : ℕ}

omit [DecidableEq A] in
theorem addRoot_indegree_some (W : Finset (A ⊕ Σ v, Fin (n v))) (v : V) :
    (D.addRoot n).indegree W (some v) =
      D.indegree W.toLeft v + (W.toRight.filter fun q => q.1 = v).card := by
  unfold indegree
  rw [← card_toLeft_add_card_toRight (u := W.filter fun a => (D.addRoot n).head a = some v)]
  congr 2
  · ext a
    simp only [mem_toLeft, mem_filter]
    simp [addRoot]
  · ext a
    simp only [mem_toRight, mem_filter]
    simp [addRoot]

omit [DecidableEq A] in
theorem addRoot_indegree_none (W : Finset (A ⊕ Σ v, Fin (n v))) :
    (D.addRoot n).indegree W none = 0 := by
  unfold indegree
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro (a | a) _ <;> simp [addRoot]

omit [DecidableEq V] [DecidableEq A] in
theorem addRoot_step {W : Finset (A ⊕ Σ v, Fin (n v))} {u v : V} (h : D.Step W.toLeft u v) :
    (D.addRoot n).Step W (some u) (some v) := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  exact ⟨.inl a, mem_toLeft.mp ha, rfl, rfl⟩

/-- A single arborescence is a state with `k = 1`. -/
theorem IsArborescence.mem_one {r : V} {F : Finset A} (h : D.IsArborescence r F) :
    F ∈ D.rootedFamily 1 r :=
  ⟨fun _ => F, fun i j hij => absurd (Subsingleton.elim i j) hij, by simp, fun _ => h⟩

theorem fiber_card [Fintype V] (v : V) :
    ((univ : Finset (Σ v, Fin (n v))).filter fun q => q.1 = v).card = n v := by
  have : ((univ : Finset (Σ v, Fin (n v))).filter fun q => q.1 = v) =
      (univ : Finset (Fin (n v))).map ⟨fun i => ⟨v, i⟩, fun i j h => by simpa using h⟩ := by
    ext ⟨w, i⟩
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro rfl
      exact ⟨i, rfl⟩
    · rintro ⟨j, hj⟩
      exact (congrArg Sigma.fst hj).symm
  rw [this, card_map, card_univ, Fintype.card_fin]

/-- A state with the added root uses all root arcs, and its other arcs form a free state. -/
theorem addRoot_state [Fintype V] [Nonempty V] (hn : ∑ v, n v = k)
    {W : Finset (A ⊕ Σ v, Fin (n v))} (hW : W ∈ (D.addRoot n).rootedFamily k none) :
    W.toRight = univ ∧ W.toLeft ∈ D.freeFamily k ∧ ∀ v, D.indegree W.toLeft v + n v = k := by
  have hQ : Fintype.card (Σ v, Fin (n v)) = k := by simp [hn]
  have hcutR : ∀ W' : Finset (A ⊕ Σ v, Fin (n v)),
      (W'.filter fun a => (D.addRoot n).tail a ∉ (univ : Finset V).map .some ∧
        (D.addRoot n).head a ∈ (univ : Finset V).map .some).card = W'.toRight.card := by
    intro W'
    rw [← card_toLeft_add_card_toRight (u := W'.filter _)]
    have h1 : (W'.filter fun a => (D.addRoot n).tail a ∉ (univ : Finset V).map .some ∧
        (D.addRoot n).head a ∈ (univ : Finset V).map .some).toLeft = ∅ := by
      ext a
      simp only [mem_toLeft, mem_filter]
      simp [addRoot]
    have h2 : (W'.filter fun a => (D.addRoot n).tail a ∉ (univ : Finset V).map .some ∧
        (D.addRoot n).head a ∈ (univ : Finset V).map .some).toRight = W'.toRight := by
      ext a
      simp only [mem_toRight, mem_filter]
      simp [addRoot]
    rw [h1, h2, card_empty, zero_add]
  have hne : ((univ : Finset V).map Function.Embedding.some).Nonempty := univ_nonempty.map
  have hno : (none : Option V) ∉ (univ : Finset V).map Function.Embedding.some := by simp
  have hr : W.toRight = univ := by
    rw [← card_eq_iff_eq_univ]
    have h1 := (D.addRoot n).rooted_cut hW hne hno
    rw [hcutR] at h1
    have h2 := card_le_univ W.toRight
    omega
  have hdeg : ∀ v, D.indegree W.toLeft v + n v = k := by
    intro v
    have h1 := (D.addRoot n).rooted_indegree hW (some v)
    rwa [if_neg (by simp), addRoot_indegree_some, hr, fiber_card] at h1
  refine ⟨hr, ?_, hdeg⟩
  obtain ⟨P, hd, hu, hP⟩ := hW
  have hge : ∀ i, 1 ≤ (P i).toRight.card := by
    intro i
    have h1 := (D.addRoot n).rooted_cut (hP i).mem_one hne hno
    rwa [hcutR] at h1
  have hsum : ∑ i, (P i).toRight.card = k := by
    have h1 : univ.biUnion (fun i => (P i).toRight) = W.toRight := by
      ext q
      simp [← hu]
    have h2 : (univ.biUnion fun i => (P i).toRight).card = k := by rw [h1, hr, card_univ, hQ]
    rwa [card_biUnion] at h2
    intro i _ j _ hij
    refine disjoint_left.mpr fun q hq hq' => ?_
    exact disjoint_left.mp (hd i j hij) (mem_toRight.mp hq) (mem_toRight.mp hq')
  have hone : ∀ i, (P i).toRight.card = 1 := by
    intro i
    by_contra hni
    have hlt : ∑ _i : Fin k, 1 < ∑ i, (P i).toRight.card :=
      sum_lt_sum (fun i _ => hge i) ⟨i, mem_univ i, lt_of_le_of_ne (hge i) (Ne.symm hni)⟩
    rw [hsum] at hlt
    simp at hlt
  refine ⟨fun i => (P i).toLeft, ?_, ?_, fun i => ?_⟩
  · intro i j hij
    refine disjoint_left.mpr fun a ha ha' => ?_
    exact disjoint_left.mp (hd i j hij) (mem_toLeft.mp ha) (mem_toLeft.mp ha')
  · ext a
    simp [← hu]
  · obtain ⟨q, hq⟩ := card_eq_one.mp (hone i)
    refine ⟨q.1, fun v hv => ?_, fun v => ?_⟩
    · refine (hP i).1 (some v) ?_
      exact hv.lift some fun _ _ h => addRoot_step h
    · have h1 := (hP i).2 (some v)
      rw [if_neg (by simp), addRoot_indegree_some, hq, filter_singleton] at h1
      change D.indegree (P i).toLeft v = _
      by_cases hv : v = q.1
      · rw [if_pos hv.symm, card_singleton] at h1
        rw [if_pos hv]
        omega
      · rw [if_neg fun h => hv h.symm, card_empty] at h1
        rw [if_neg hv]
        omega

omit [DecidableEq A] in
/-- An arborescence has fewer arcs inside a nonempty set than vertices of the set. -/
theorem IsArborescence.inner_lt [Finite V] {r : V} {F : Finset A} (h : D.IsArborescence r F)
    {X : Finset V} (hX : X.Nonempty) : D.inner F X + 1 ≤ X.card := by
  classical
  have h1 := D.cut_add_inner F X
  have h2 : ∑ v ∈ X, D.indegree F v = ∑ v ∈ X, if v = r then 0 else 1 :=
    sum_congr rfl fun v _ => h.2 v
  by_cases hr : r ∈ X
  · have h3 : (∑ v ∈ X, if v = r then 0 else 1) + 1 = X.card := by
      rw [← add_sum_erase X _ hr, if_pos rfl, zero_add, ← card_erase_add_one hr, card_eq_sum_ones]
      congr 1
      exact sum_congr rfl fun v hv => if_neg (mem_erase.mp hv).1
    omega
  · have h3 : (∑ v ∈ X, if v = r then 0 else 1) = X.card := by
      rw [card_eq_sum_ones]
      exact sum_congr rfl fun v hv => if_neg fun e : v = r => hr (e ▸ hv)
    have h4 : 1 ≤ D.cut F X := D.rooted_cut h.mem_one hX hr
    omega

/-- Free states by indegrees and inner arcs. -/
structure FreeCond (D : Multidigraph V A) (k : ℕ) (S : Finset A) [Fintype V] : Prop where
  deg : ∀ v, D.indegree S v ≤ k
  card : S.card + k = k * Fintype.card V
  inner : ∀ X : Finset V, X.Nonempty → D.inner S X + k ≤ k * X.card

theorem freeCond_of_mem [Fintype V] [Nonempty V] {S : Finset A} (hS : S ∈ D.freeFamily k) :
    FreeCond D k S := by
  obtain ⟨P, hd, rfl, hP⟩ := hS
  choose r hr using hP
  have hdis : ∀ (p : A → Prop) [DecidablePred p], ((univ.biUnion P).filter p).card =
      ∑ i, ((P i).filter p).card := by
    intro p _
    rw [filter_biUnion, card_biUnion fun i _ j _ hij => disjoint_filter_filter (hd i j hij)]
  refine ⟨fun v => ?_, ?_, fun X hX => ?_⟩
  · unfold indegree
    rw [hdis]
    calc _ ≤ ∑ _i : Fin k, 1 := sum_le_sum fun i _ => by
          have := (hr i).2 v
          unfold indegree at this
          rw [this]
          split_ifs <;> omega
      _ = k := by simp
  · rw [card_biUnion fun i _ j _ hij => hd i j hij]
    have h1 : ∀ i ∈ (univ : Finset (Fin k)), (P i).card = Fintype.card V - 1 := fun i _ => by
      rw [D.rooted_card (hr i).mem_one, one_mul]
    rw [sum_congr rfl h1, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← Nat.mul_succ]
    have := Fintype.card_pos (α := V)
    congr 1
    omega
  · unfold inner
    rw [hdis]
    calc _ = ∑ i : Fin k, (((P i).filter fun a => D.Inside a X).card + 1) := by
          rw [sum_add_distrib]; simp
      _ ≤ ∑ _i : Fin k, X.card := sum_le_sum fun i _ => (hr i).inner_lt hX
      _ = k * X.card := by simp

omit [DecidableEq A] in
theorem sum_indegree [Fintype V] (S : Finset A) : ∑ v, D.indegree S v = S.card :=
  (card_eq_sum_card_fiberwise (f := D.head) (t := univ) fun a _ => by simp).symm

/-- A free state with the added root arcs is a state of the larger digraph. -/
theorem addRoot_mem [Fintype V] {S : Finset A} (h : FreeCond D k S)
    (hn : ∀ v, D.indegree S v + n v = k) :
    S.disjSum univ ∈ (D.addRoot n).rootedFamily k none := by
  have hdeg : ∀ v, (D.addRoot n).indegree (S.disjSum univ) v = if v = none then 0 else k := by
    rintro (_ | v)
    · rw [addRoot_indegree_none, if_pos rfl]
    · rw [addRoot_indegree_some, toLeft_disjSum, toRight_disjSum, fiber_card, if_neg (by simp)]
      exact hn v
  refine (D.addRoot n).mem_rootedFamily_iff.mpr ⟨hdeg, fun X hX hr => ?_⟩
  have h1 := (D.addRoot n).cut_add_inner (S.disjSum univ) X
  have h2 : ∑ v ∈ X, (D.addRoot n).indegree (S.disjSum univ) v = k * X.card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun v hv => by rw [hdeg, if_neg fun e : v = none => hr (e ▸ hv)]
  let Y : Finset V := univ.filter fun v => some v ∈ X
  have hY : Y.map .some = X := by
    ext (_ | v)
    · simp [hr]
    · simp [Y]
  have hYn : Y.Nonempty := by
    rw [← map_nonempty (f := Function.Embedding.some), hY]
    exact hX
  have h3 : (D.addRoot n).inner (S.disjSum univ) X = D.inner S Y := by
    unfold inner
    rw [← card_toLeft_add_card_toRight]
    have e1 : ((S.disjSum univ).filter fun a => (D.addRoot n).Inside a X).toLeft =
        S.filter fun a => D.Inside a Y := by
      ext a
      simp only [mem_toLeft, mem_filter]
      simp [addRoot, Inside, Y]
    have e2 : ((S.disjSum univ).filter fun a => (D.addRoot n).Inside a X).toRight = ∅ := by
      ext a
      simp only [mem_toRight, mem_filter]
      simp [addRoot, Inside, hr]
    rw [e1, e2, card_empty, add_zero]
  have h4 := h.inner Y hYn
  have h5 : X.card = Y.card := by rw [← hY, card_map]
  rw [h5] at h2
  omega

theorem mem_freeFamily_iff [Fintype V] [Nonempty V] {S : Finset A} :
    S ∈ D.freeFamily k ↔ FreeCond D k S := by
  refine ⟨freeCond_of_mem, fun h => ?_⟩
  have hn : ∀ v, D.indegree S v + (k - D.indegree S v) = k := fun v => by
    have := h.deg v
    omega
  have hm := addRoot_mem h hn
  have hs : ∑ v, (k - D.indegree S v) = k := by
    have h1 : ∑ v, D.indegree S v + ∑ v, (k - D.indegree S v) = k * Fintype.card V := by
      rw [← sum_add_distrib, sum_congr rfl fun v _ => hn v]
      simp [mul_comm]
    rw [sum_indegree] at h1
    have := h.card
    omega
  have := (addRoot_state hs hm).2.1
  rwa [toLeft_disjSum] at this

theorem inner_swap {S : Finset A} {a f : A} (ha : a ∈ S) (hf : f ∉ S) (X : Finset V) :
    D.inner (insert f (S.erase a)) X + (if D.Inside a X then 1 else 0) =
      D.inner S X + (if D.Inside f X then 1 else 0) := by
  have h1 : D.inner (S.erase a) X + (if D.Inside a X then 1 else 0) = D.inner S X := by
    unfold inner
    rw [filter_erase]
    split_ifs with h
    · exact card_erase_add_one (mem_filter.mpr ⟨ha, h⟩)
    · have h' : a ∉ S.filter fun a => D.Inside a X := fun hm => h (mem_filter.mp hm).2
      rw [erase_eq_of_notMem h', add_zero]
  have h2 : D.inner (insert f (S.erase a)) X =
      D.inner (S.erase a) X + (if D.Inside f X then 1 else 0) := by
    unfold inner
    rw [filter_insert]
    split_ifs with h
    · exact card_insert_of_notMem fun hm => hf (mem_of_mem_erase (mem_filter.mp hm).1)
    · rfl
  omega

omit [DecidableEq A] in
/-- The number of inner arcs is supermodular. -/
theorem inner_supermodular (S : Finset A) (X Y : Finset V) :
    D.inner S X + D.inner S Y ≤ D.inner S (X ∩ Y) + D.inner S (X ∪ Y) := by
  simp only [inner, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  simp only [Inside, mem_inter, mem_union]
  by_cases h1 : D.tail a ∈ X <;> by_cases h2 : D.tail a ∈ Y <;> by_cases h3 : D.head a ∈ X <;>
    by_cases h4 : D.head a ∈ Y <;> simp [h1, h2, h3, h4]

/-- Lemma 5.1 of the source. -/
theorem exists_root_exchange [Finite V] [Nonempty V] {S T : Finset A} (hS : S ∈ D.freeFamily k)
    (hT : T ∈ D.freeFamily k) {v : V} (hv : D.indegree S v < D.indegree T v) :
    ∃ a ∈ S \ T, ∃ f ∈ T \ S, insert f (S.erase a) ∈ D.freeFamily k := by
  classical
  have := Fintype.ofFinite V
  have cS := freeCond_of_mem hS
  have cT := freeCond_of_mem hT
  obtain ⟨f, hfT, hfS⟩ := exists_mem_notMem_of_card_lt_card hv
  obtain ⟨hfT, hfv⟩ := mem_filter.mp hfT
  replace hfS : f ∉ S := fun h => hfS (mem_filter.mpr ⟨h, hfv⟩)
  let 𝒞 : Finset (Finset V) :=
    univ.filter fun X => D.Inside f X ∧ D.inner S X + k = k * X.card
  have huniv : ∀ U : Finset A, D.inner U univ = U.card := fun U => by
    unfold inner
    rw [filter_true_of_mem fun a _ => ⟨mem_univ _, mem_univ _⟩]
  obtain ⟨X, hX, hmin⟩ := exists_min_image 𝒞 card ⟨univ, mem_filter.mpr
    ⟨mem_univ _, ⟨mem_univ _, mem_univ _⟩, by rw [huniv, card_univ]; exact cS.card⟩⟩
  obtain ⟨-, hfX, hXk⟩ := mem_filter.mp hX
  have hex : ∃ a ∈ S \ T, D.Inside a X := by
    by_contra hcon
    push Not at hcon
    have hss : (S.filter fun a => D.Inside a X) ⊂ T.filter fun a => D.Inside a X := by
      refine (ssubset_iff_of_subset fun a ha => ?_).mpr
        ⟨f, mem_filter.mpr ⟨hfT, hfX⟩, fun hm => hfS (mem_filter.mp hm).1⟩
      obtain ⟨h1, h2⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨?_, h2⟩
      by_contra h3
      exact hcon a (mem_sdiff.mpr ⟨h1, h3⟩) h2
    have h1 := card_lt_card hss
    have h2 := cT.inner X ⟨_, hfX.1⟩
    unfold inner at h2 hXk
    omega
  obtain ⟨a, ha, haX⟩ := hex
  have haS := (mem_sdiff.mp ha).1
  refine ⟨a, ha, f, mem_sdiff.mpr ⟨hfT, hfS⟩, mem_freeFamily_iff.mpr ⟨fun w => ?_, ?_, ?_⟩⟩
  · have hsub : D.indegree (insert f (S.erase a)) w ≤
        D.indegree S w + if D.head f = w then 1 else 0 := by
      unfold indegree
      rw [filter_insert]
      have h1 : ((S.erase a).filter fun b => D.head b = w).card ≤
          (S.filter fun b => D.head b = w).card :=
        card_le_card (filter_subset_filter _ (erase_subset _ _))
      split_ifs
      · exact (card_insert_le _ _).trans (by omega)
      · omega
    have h2 := cS.deg w
    have h3 := cT.deg w
    split_ifs at hsub with hw
    · have : D.indegree S w < D.indegree T w := by
        rw [← hw, hfv]
        exact hv
      omega
    · omega
  · rw [card_insert_of_notMem fun h => hfS (mem_of_mem_erase h), card_erase_add_one haS]
    exact cS.card
  · intro Z hZ
    have h1 := inner_swap (D := D) haS hfS Z
    have h2 := cS.inner Z hZ
    by_contra hlt
    by_cases hfZ : D.Inside f Z
    · by_cases haZ : D.Inside a Z
      · rw [if_pos hfZ, if_pos haZ] at h1
        omega
      · rw [if_pos hfZ, if_neg haZ] at h1
        have h3 := inner_supermodular (D := D) S X Z
        have h4 := cS.inner (X ∩ Z) ⟨_, mem_inter.mpr ⟨hfX.1, hfZ.1⟩⟩
        have h5 := cS.inner (X ∪ Z) ⟨_, mem_union_left _ hfX.1⟩
        have h6 : k * (X ∩ Z).card + k * (X ∪ Z).card = k * X.card + k * Z.card := by
          rw [← mul_add, ← mul_add, card_inter_add_card_union]
        have hle := hmin (X ∩ Z) (mem_filter.mpr ⟨mem_univ _,
          ⟨mem_inter.mpr ⟨hfX.1, hfZ.1⟩, mem_inter.mpr ⟨hfX.2, hfZ.2⟩⟩, by omega⟩)
        have h7 := eq_of_subset_of_card_le inter_subset_left hle
        have h8 : X ⊆ Z := h7 ▸ inter_subset_right
        exact haZ ⟨h8 haX.1, h8 haX.2⟩
    · rw [if_neg hfZ] at h1
      omega

end Multidigraph

/-- The bound for free roots in additive form. -/
theorem exists_sequence_free {V A : Type*} [Finite V] [Nonempty V] [DecidableEq V] [DecidableEq A]
    (D : Multidigraph V A) {k : ℕ} (hk : 1 ≤ k) (p : ℕ) : ∀ S ∈ D.freeFamily k,
      ∀ T ∈ D.freeFamily k, (S \ T).card = p →
        ∃ l n, l + n ≤ 2 * p ∧ p ≤ k * n ∧ HasSequence (D.freeFamily k) S T l := by
  have := Fintype.ofFinite V
  induction p with
  | zero =>
    intro S hS T hT hp
    have hsub : S ⊆ T := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hp)
    have h1 := (Multidigraph.freeCond_of_mem hS).card
    have h2 := (Multidigraph.freeCond_of_mem hT).card
    exact ⟨0, 0, by omega, by omega,
      hasSequence_zero.mpr ⟨hS, eq_of_subset_of_card_le hsub (by omega)⟩⟩
  | succ p ih =>
    intro S hS T hT hp
    have cS := Multidigraph.freeCond_of_mem hS
    have cT := Multidigraph.freeCond_of_mem hT
    by_cases hv : ∃ v, D.indegree S v < D.indegree T v
    · obtain ⟨v, hv⟩ := hv
      obtain ⟨a, ha, f, hf, hU⟩ := Multidigraph.exists_root_exchange hS hT hv
      have hd : insert f (S.erase a) \ T = (S \ T).erase a := by
        ext x
        simp only [mem_sdiff, mem_insert, mem_erase]
        rw [mem_sdiff] at hf
        constructor
        · rintro ⟨rfl | h, hx⟩
          · exact absurd hf.1 hx
          · exact ⟨h.1, h.2, hx⟩
        · exact fun h => ⟨Or.inr ⟨h.1, h.2.1⟩, h.2.2⟩
      have h1 := card_erase_add_one ha
      obtain ⟨l, n, hl, hn, hseq⟩ := ih _ hU T hT (by rw [hd]; omega)
      refine ⟨l + 1, n + 1, by omega, ?_, hasSequence_succ.mpr ⟨hS, _,
        exchange_iff_erase_insert.mpr ⟨a, (mem_sdiff.mp ha).1, f, (mem_sdiff.mp hf).2, rfl⟩, hseq⟩⟩
      rw [mul_add, mul_one]
      omega
    · push Not at hv
      have heq : ∀ v, D.indegree T v = D.indegree S v := by
        have h1 : ∑ v, D.indegree T v = ∑ v, D.indegree S v := by
          rw [Multidigraph.sum_indegree, Multidigraph.sum_indegree]
          have := cS.card
          have := cT.card
          omega
        exact fun v => (sum_eq_sum_iff_of_le fun v _ => hv v).mp h1 v (mem_univ v)
      let n : V → ℕ := fun v => k - D.indegree S v
      have hnS : ∀ v, D.indegree S v + n v = k := fun v => by
        have := cS.deg v
        simp only [n]
        omega
      have hnT : ∀ v, D.indegree T v + n v = k := fun v => by
        rw [heq]
        exact hnS v
      have hs : ∑ v, n v = k := by
        have h1 : ∑ v, D.indegree S v + ∑ v, n v = k * Fintype.card V := by
          rw [← sum_add_distrib, sum_congr rfl fun v _ => hnS v]
          simp [mul_comm]
        rw [Multidigraph.sum_indegree] at h1
        have := cS.card
        omega
      have hd : (S.disjSum univ \ T.disjSum univ : Finset (A ⊕ Σ v, Fin (n v))).card = p + 1 := by
        rw [card_disjSum_sdiff, hp]
        simp
      obtain ⟨l, m, hl, hm, hseq⟩ := exists_sequence_k (D.addRoot n) none hk (p + 1) _
        (Multidigraph.addRoot_mem cS hnS) _ (Multidigraph.addRoot_mem cT hnT) hd
      refine ⟨l, m, hl, hm, ?_⟩
      obtain ⟨t, h0, hlast, hF, hE⟩ := hseq
      refine ⟨fun i => (t i).toLeft, ?_, ?_, fun i => (Multidigraph.addRoot_state hs (hF i)).2.1,
        fun i => ?_⟩
      · simp only [h0, toLeft_disjSum]
      · simp only [hlast, toLeft_disjSum]
      · have e : ∀ j, t j = (t j).toLeft.disjSum univ := fun j => by
          conv_lhs => rw [← toLeft_disjSum_toRight (u := t j)]
          rw [(Multidigraph.addRoot_state hs (hF j)).1]
        have hEi := hE i
        rw [e i.castSucc, e i.succ] at hEi
        unfold Exchange at hEi
        rw [card_disjSum_sdiff, card_disjSum_sdiff] at hEi
        simpa [Exchange] using hEi

/-- The uniform bound `2 p - ⌈p / k⌉` for free roots, every `k ≥ 1` and every `p`. -/
theorem withinFree_k {k : ℕ} (hk : 1 ≤ k) (p : ℕ) :
    WithinFree k p (2 * p - (p + k - 1) / k) := by
  intro V A _ _ _ _ D S hS T hT hp
  have : Nonempty V := by
    obtain ⟨P, -, -, hP⟩ := hS
    exact ⟨(hP ⟨0, hk⟩).choose⟩
  obtain ⟨l, n, hl, hn, hseq⟩ := exists_sequence_free D hk p S hS T hT hp
  refine ⟨l, ?_, hseq⟩
  have h1 : (p + k - 1) / k ≤ n := by
    rw [Nat.div_le_iff_le_mul_add_pred hk]
    omega
  omega

/-- The uniform bound `⌊3p/2⌋` for two arborescences with free roots. -/
theorem withinFree_two (p : ℕ) : WithinFree 2 p (3 * p / 2) := by
  have h := withinFree_k (k := 2) (by omega) p
  rwa [show 2 * p - (p + 2 - 1) / 2 = 3 * p / 2 by omega] at h

end ArborescencePacking
