import ArborescencePacking.Sanity

/-!
# Gluing at the root

Two digraphs glued at their roots: the family of unions of `k` arborescences is the product of the
two families, and distances add. Hence `Attained k p n` and `Attained k q m` give
`Attained k (p + q) (n + m)`; with Example 1.3 this gives `Attained 2 p (3 * p / 2)` for every `p`.
-/

set_option autoImplicit false

namespace ArborescencePacking

open Finset Relation

namespace Multidigraph

variable {V W A B : Type*}

/-- The vertices of two digraphs glued at the roots `r` and `s`. -/
abbrev Wedge (r : V) (s : W) : Type _ := {p : V × W // p.1 = r ∨ p.2 = s}

/-- A vertex of the first digraph. -/
def wl (r : V) (s : W) (v : V) : Wedge r s := ⟨(v, s), .inr rfl⟩

/-- A vertex of the second digraph. -/
def wr (r : V) (s : W) (w : W) : Wedge r s := ⟨(r, w), .inl rfl⟩

/-- Two digraphs glued at the roots `r` and `s`. -/
def glue (D : Multidigraph V A) (E : Multidigraph W B) (r : V) (s : W) :
    Multidigraph (Wedge r s) (A ⊕ B) where
  tail := Sum.elim (fun a => wl r s (D.tail a)) fun b => wr r s (E.tail b)
  head := Sum.elim (fun a => wl r s (D.head a)) fun b => wr r s (E.head b)

variable {D : Multidigraph V A} {E : Multidigraph W B} {r : V} {s : W}

theorem wl_inj {v w : V} : wl r s v = wl r s w ↔ v = w := by simp [wl]

theorem wr_inj {v w : W} : wr r s v = wr r s w ↔ v = w := by simp [wr]

theorem wl_eq_wr {v : V} {w : W} : wl r s v = wr r s w ↔ v = r ∧ w = s := by
  simp [wl, wr, eq_comm]

theorem wr_eq_wl {v : V} {w : W} : wr r s w = wl r s v ↔ v = r ∧ w = s := by
  rw [eq_comm, wl_eq_wr]

theorem wl_root : wl r s r = wr r s s := rfl

theorem wedge_cases (p : Wedge r s) : (∃ v, p = wl r s v) ∨ ∃ w, p = wr r s w := by
  obtain ⟨⟨v, w⟩, rfl | rfl⟩ := p
  · exact .inr ⟨w, rfl⟩
  · exact .inl ⟨v, rfl⟩

variable [DecidableEq V] [DecidableEq W]

theorem glue_indegree_wl (F : Finset A) (G : Finset B) {v : V} (hv : v ≠ r) :
    (glue D E r s).indegree (F.disjSum G) (wl r s v) = D.indegree F v := by
  rw [indegree, indegree,
    ← card_map (s := F.filter fun a => D.head a = v) (Function.Embedding.inl (β := B))]
  refine congrArg card (Finset.ext ?_)
  rintro (a | b) <;> rw [mem_filter] <;> simp [glue, wl_inj, wr_eq_wl, hv]

theorem glue_indegree_wr (F : Finset A) (G : Finset B) {w : W} (hw : w ≠ s) :
    (glue D E r s).indegree (F.disjSum G) (wr r s w) = E.indegree G w := by
  rw [indegree, indegree,
    ← card_map (s := G.filter fun b => E.head b = w) (Function.Embedding.inr (α := A))]
  refine congrArg card (Finset.ext ?_)
  rintro (a | b) <;> rw [mem_filter] <;> simp [glue, wr_inj, wl_eq_wr, hw]

theorem glue_indegree_root (F : Finset A) (G : Finset B) :
    (glue D E r s).indegree (F.disjSum G) (wl r s r) = D.indegree F r + E.indegree G s := by
  rw [indegree, indegree, indegree, ← card_disjSum]
  refine congrArg card (Finset.ext ?_)
  rintro (a | b) <;> rw [mem_filter] <;> simp [glue, wl_inj, wr_eq_wl]

omit [DecidableEq V] [DecidableEq W] in
theorem glue_step_wl {F : Finset A} {G : Finset B} {u v : V} (h : D.Step F u v) :
    (glue D E r s).Step (F.disjSum G) (wl r s u) (wl r s v) := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  exact ⟨.inl a, by simp [ha], rfl, rfl⟩

omit [DecidableEq V] [DecidableEq W] in
theorem glue_step_wr {F : Finset A} {G : Finset B} {u v : W} (h : E.Step G u v) :
    (glue D E r s).Step (F.disjSum G) (wr r s u) (wr r s v) := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  exact ⟨.inr a, by simp [ha], rfl, rfl⟩

/-- Arborescences of the glued digraph are pairs of arborescences. -/
theorem glue_isArborescence [Finite V] [Finite W] {F : Finset A} {G : Finset B} :
    (glue D E r s).IsArborescence (wl r s r) (F.disjSum G) ↔
      D.IsArborescence r F ∧ E.IsArborescence s G := by
  constructor
  · rintro ⟨hac, hdeg⟩
    have h0 := hdeg (wl r s r)
    rw [if_pos rfl, glue_indegree_root] at h0
    refine ⟨⟨fun v p => hac (wl r s v) (p.lift _ fun _ _ => glue_step_wl), fun v => ?_⟩,
      ⟨fun v p => hac (wr r s v) (p.lift _ fun _ _ => glue_step_wr), fun w => ?_⟩⟩
    · split_ifs with hv
      · rw [hv]; omega
      · have := hdeg (wl r s v)
        rwa [glue_indegree_wl F G hv, if_neg (by rwa [wl_inj])] at this
    · split_ifs with hw
      · rw [hw]; omega
      · have := hdeg (wr r s w)
        rwa [glue_indegree_wr F G hw, if_neg (by rw [wr_eq_wl]; exact fun h => hw h.2)] at this
  · rintro ⟨hF, hG⟩
    refine isArborescence_iff_reaches _ |>.mpr ⟨fun p => ?_, fun p => ?_⟩
    · by_cases hp : p = wl r s r
      · rw [if_pos hp, hp, glue_indegree_root, hF.2, hG.2, if_pos rfl, if_pos rfl]
      · rw [if_neg hp]
        obtain ⟨v, rfl⟩ | ⟨w, rfl⟩ := wedge_cases p
        · have hv : v ≠ r := fun h => hp (by rw [h])
          rw [glue_indegree_wl F G hv, hF.2, if_neg hv]
        · have hw : w ≠ s := fun h => hp (by rw [h, wl_root])
          rw [glue_indegree_wr F G hw, hG.2, if_neg hw]
    · obtain ⟨v, rfl⟩ | ⟨w, rfl⟩ := wedge_cases p
      · exact (hF.reaches v).lift _ fun _ _ => glue_step_wl
      · rw [wl_root]
        exact (hG.reaches w).lift _ fun _ _ => glue_step_wr

variable [DecidableEq A] [DecidableEq B]

/-- The family of the glued digraph is the product of the two families. -/
theorem glue_rootedFamily [Finite V] [Finite W] {k : ℕ} {S : Finset A} {T : Finset B} :
    S.disjSum T ∈ (glue D E r s).rootedFamily k (wl r s r) ↔
      S ∈ D.rootedFamily k r ∧ T ∈ E.rootedFamily k s := by
  constructor
  · rintro ⟨P, hd, hu, hP⟩
    have hP' : ∀ i, D.IsArborescence r (P i).toLeft ∧ E.IsArborescence s (P i).toRight := fun i =>
      glue_isArborescence.mp (by rw [toLeft_disjSum_toRight]; exact hP i)
    have hm : ∀ x, (∃ i, x ∈ P i) ↔ x ∈ S.disjSum T := fun x => by rw [← hu]; simp
    refine ⟨⟨fun i => (P i).toLeft, fun i j hij => ?_, ?_, fun i => (hP' i).1⟩,
      ⟨fun i => (P i).toRight, fun i j hij => ?_, ?_, fun i => (hP' i).2⟩⟩
    · exact disjoint_left.mpr fun a ha hb =>
        disjoint_left.mp (hd i j hij) (mem_toLeft.mp ha) (mem_toLeft.mp hb)
    · ext a
      simpa using hm (.inl a)
    · exact disjoint_left.mpr fun a ha hb =>
        disjoint_left.mp (hd i j hij) (mem_toRight.mp ha) (mem_toRight.mp hb)
    · ext a
      simpa using hm (.inr a)
  · rintro ⟨⟨P, hd, rfl, hP⟩, ⟨Q, hd', rfl, hQ⟩⟩
    refine ⟨fun i => (P i).disjSum (Q i), fun i j hij => ?_, ?_, fun i =>
      glue_isArborescence.mpr ⟨hP i, hQ i⟩⟩
    · rw [disjoint_left]
      rintro (a | a) ha hb
      · exact disjoint_left.mp (hd i j hij) (inl_mem_disjSum.mp ha) (inl_mem_disjSum.mp hb)
      · exact disjoint_left.mp (hd' i j hij) (inr_mem_disjSum.mp ha) (inr_mem_disjSum.mp hb)
    · ext (a | a) <;> simp

end Multidigraph

section Distances

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

theorem disjSum_sdiff (S U : Finset A) (T W : Finset B) :
    S.disjSum T \ U.disjSum W = (S \ U).disjSum (T \ W) := by
  ext (a | b) <;> simp

theorem card_disjSum_sdiff (S U : Finset A) (T W : Finset B) :
    (S.disjSum T \ U.disjSum W).card = (S \ U).card + (T \ W).card := by
  rw [disjSum_sdiff, card_disjSum]

theorem HasSequence.mem_left {𝓕 : Set (Finset A)} {S T : Finset A} {l : ℕ}
    (h : HasSequence 𝓕 S T l) : S ∈ 𝓕 := by
  obtain ⟨t, rfl, -, hF, -⟩ := h
  exact hF 0

theorem HasSequence.trans {𝓕 : Set (Finset A)} {S U T : Finset A} {l m : ℕ}
    (h : HasSequence 𝓕 S U l) (h' : HasSequence 𝓕 U T m) : HasSequence 𝓕 S T (l + m) := by
  induction l generalizing S with
  | zero =>
    obtain ⟨_, rfl⟩ := hasSequence_zero.mp h
    rwa [zero_add]
  | succ l ih =>
    obtain ⟨hS, R, hR, hRU⟩ := hasSequence_succ.mp h
    rw [Nat.succ_add]
    exact hasSequence_succ.mpr ⟨hS, R, hR, ih hRU⟩

theorem HasSequence.map {𝓕 : Set (Finset A)} {𝓖 : Set (Finset B)} (f : Finset A → Finset B)
    (hf : ∀ S ∈ 𝓕, f S ∈ 𝓖) (hE : ∀ S T, Exchange S T → Exchange (f S) (f T))
    {S T : Finset A} {l : ℕ} (h : HasSequence 𝓕 S T l) : HasSequence 𝓖 (f S) (f T) l := by
  obtain ⟨t, rfl, rfl, hF, hEx⟩ := h
  exact ⟨fun i => f (t i), rfl, rfl, fun i => hf _ (hF i), fun i => hE _ _ (hEx i)⟩

variable {𝓕 : Set (Finset A)} {𝓖 : Set (Finset B)} {𝓗 : Set (Finset (A ⊕ B))}
  (hH : ∀ S T, S.disjSum T ∈ 𝓗 ↔ S ∈ 𝓕 ∧ T ∈ 𝓖)

include hH

theorem HasSequence.prod {S S' : Finset A} {T T' : Finset B} {l m : ℕ}
    (h : HasSequence 𝓕 S S' l) (h' : HasSequence 𝓖 T T' m) :
    HasSequence 𝓗 (S.disjSum T) (S'.disjSum T') (l + m) := by
  have hT := h'.mem_left
  have hS' : S' ∈ 𝓕 := by
    obtain ⟨t, -, rfl, hF, -⟩ := h
    exact hF _
  refine HasSequence.trans (U := S'.disjSum T)
    (h.map (fun R => R.disjSum T) (fun R hR => (hH R T).mpr ⟨hR, hT⟩) ?_)
    (h'.map (fun R => S'.disjSum R) (fun R hR => (hH S' R).mpr ⟨hS', hR⟩) ?_)
  · intro R R' hR
    simpa [Exchange, card_disjSum_sdiff] using hR
  · intro R R' hR
    simpa [Exchange, card_disjSum_sdiff] using hR

/-- A sequence in a product of two families of equicardinal sets splits. -/
theorem HasSequence.split (hF : ∀ S ∈ 𝓕, ∀ T ∈ 𝓕, S.card = T.card) {S S' : Finset A}
    {T T' : Finset B} {l : ℕ} (h : HasSequence 𝓗 (S.disjSum T) (S'.disjSum T') l) :
    ∃ m n, m + n = l ∧ HasSequence 𝓕 S S' m ∧ HasSequence 𝓖 T T' n := by
  induction l generalizing S T with
  | zero =>
    obtain ⟨hm, he⟩ := hasSequence_zero.mp h
    obtain ⟨hS, hT⟩ := (hH S T).mp hm
    have e1 : S = S' := by
      ext a
      rw [← inl_mem_disjSum (t := T), he, inl_mem_disjSum]
    have e2 : T = T' := by
      ext a
      rw [← inr_mem_disjSum (s := S), he, inr_mem_disjSum]
    exact ⟨0, 0, rfl, hasSequence_zero.mpr ⟨hS, e1⟩, hasSequence_zero.mpr ⟨hT, e2⟩⟩
  | succ l ih =>
    obtain ⟨hm, U, hU, hseq⟩ := hasSequence_succ.mp h
    obtain ⟨hS, hT⟩ := (hH S T).mp hm
    rw [← toLeft_disjSum_toRight (u := U)] at hU hseq
    obtain ⟨hUl, hUr⟩ := (hH _ _).mp hseq.mem_left
    obtain ⟨m, n, hmn, h1, h2⟩ := ih hseq
    generalize U.toLeft = Ul at *
    generalize U.toRight = Ur at *
    obtain ⟨ha, hb⟩ := hU
    rw [card_disjSum_sdiff] at ha hb
    have hc := hF S hS Ul hUl
    have hs := card_sdiff_add_card_inter S Ul
    have hs' := card_sdiff_add_card_inter Ul S
    rw [inter_comm] at hs'
    obtain h0 | h0 : (S \ Ul).card = 0 ∨ (S \ Ul).card = 1 := by omega
    · have he : S = Ul := Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0))
        (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
      subst he
      exact ⟨m, n + 1, by omega, h1, hasSequence_succ.mpr ⟨hT, Ur, ⟨by omega, by omega⟩, h2⟩⟩
    · have he : T = Ur := Subset.antisymm
        (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
        (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
      subst he
      exact ⟨m + 1, n, by omega, hasSequence_succ.mpr ⟨hS, Ul, ⟨by omega, by omega⟩, h1⟩, h2⟩

theorem IsDistance.prod (hF : ∀ S ∈ 𝓕, ∀ T ∈ 𝓕, S.card = T.card) {S S' : Finset A}
    {T T' : Finset B} {m n : ℕ} (h : IsDistance 𝓕 S S' m) (h' : IsDistance 𝓖 T T' n) :
    IsDistance 𝓗 (S.disjSum T) (S'.disjSum T') (m + n) := by
  refine ⟨HasSequence.prod hH h.1 h'.1, fun l hl => ?_⟩
  obtain ⟨a, b, rfl, ha, hb⟩ := HasSequence.split hH hF hl
  exact add_le_add (h.2 ha) (h'.2 hb)

end Distances

/-- Gluing at the root: differences and distances add. -/
theorem Attained.add {k p q m n : ℕ} (h : Attained k p m) (h' : Attained k q n) :
    Attained k (p + q) (m + n) := by
  obtain ⟨V, A, _, _, _, _, D, r, S, hS, S', hS', hp, hm⟩ := h
  obtain ⟨W, B, _, _, _, _, E, s, T, hT, T', hT', hq, hn⟩ := h'
  have hH (S : Finset A) (T : Finset B) := Multidigraph.glue_rootedFamily (D := D) (E := E)
    (r := r) (s := s) (k := k) (S := S) (T := T)
  have := Fintype.ofFinite V
  refine ⟨Multidigraph.Wedge r s, A ⊕ B, inferInstance, inferInstance, inferInstance, inferInstance,
    Multidigraph.glue D E r s, Multidigraph.wl r s r, S.disjSum T, (hH S T).mpr ⟨hS, hT⟩,
    S'.disjSum T', (hH S' T').mpr ⟨hS', hT'⟩, by rw [card_disjSum_sdiff, hp, hq],
    IsDistance.prod hH (fun X hX Y hY => ?_) hm hn⟩
  rw [D.rooted_card hX, D.rooted_card hY]

theorem attained_two_zero : Attained 2 0 0 := by
  refine ⟨Fin 3, Fin 8, inferInstance, inferInstance, inferInstance, inferInstance, Sanity.par, 0,
    _, Sanity.par₀, _, Sanity.par₀, by simp, hasSequence_zero.mpr ⟨Sanity.par₀, rfl⟩,
    fun _ _ => Nat.zero_le _⟩

theorem attained_two_one : Attained 2 1 1 :=
  ⟨Fin 6, Fin 12, inferInstance, inferInstance, inferInstance, inferInstance, Sanity.ex, 0,
    _, Sanity.exS_mem, _, Sanity.exT₁_mem, by decide, Sanity.ex_distance_one⟩

/-- A lower bound: distance four occurs for `k = 2` and `|S \ T| = 3`. -/
theorem four : StatementFour := Sanity.attained_two_three.add attained_two_one

/-- Distance `⌊3p/2⌋` occurs for every `p` and `k = 2`. -/
theorem attained_two (p : ℕ) : Attained 2 p (3 * p / 2) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    match p, ih with
    | 0, _ => exact attained_two_zero
    | 1, _ => exact attained_two_one
    | p + 2, ih =>
      have h := (ih p (by omega)).add Sanity.attained_two_three
      rwa [show 3 * p / 2 + 3 = 3 * (p + 2) / 2 by omega] at h

/-- No uniform bound below `⌊3p/2⌋` holds. -/
theorem not_within_two {p m : ℕ} (h : m < 3 * p / 2) : ¬ Within 2 p m :=
  not_within_of_attained (attained_two p) h

end ArborescencePacking
