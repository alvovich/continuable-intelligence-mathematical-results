import DoubleTreeMinors.VertexMenger

/-! # Vertex separations, trimmed linkages, and the intervening separation criterion -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors

variable {V : Type*} [DecidableEq V]

/-- A graph separation with its actual left and right vertex sets. -/
structure Separation (G : SimpleGraph V) where
  left : Finset V
  right : Finset V
  covers : ∀ v, v ∈ left ∨ v ∈ right
  noncross : ∀ {a b}, a ∈ left → a ∉ right → b ∈ right → b ∉ left → ¬ G.Adj a b

namespace Separation

variable {G : SimpleGraph V}

def middle (S : Separation G) : Finset V := S.left ∩ S.right

/-- The coordinate order on separations. -/
def Before (S T : Separation G) : Prop := S.left ⊆ T.left ∧ T.right ⊆ S.right

omit [DecidableEq V] in
theorem before_refl (S : Separation G) : S.Before S := ⟨Subset.rfl, Subset.rfl⟩

omit [DecidableEq V] in
theorem before_trans {S T U : Separation G} (h : S.Before T) (h' : T.Before U) :
    S.Before U := ⟨h.1.trans h'.1, h'.2.trans h.2⟩

omit [DecidableEq V] in
theorem ext_sets {S T : Separation G} (hl : S.left = T.left) (hr : S.right = T.right) :
    S = T := by cases S; cases T; congr

/-- Any path from the left side to the right side visits a separator vertex. -/
theorem hits_middle (S : Separation G) {a b : V} (p : G.Walk a b)
    (ha : a ∈ S.left) (hb : b ∈ S.right) : ∃ v ∈ p.support, v ∈ S.middle := by
  induction p with
  | nil => exact ⟨_, Walk.start_mem_support _, mem_inter.mpr ⟨ha, hb⟩⟩
  | cons e p ih =>
    rename_i a b c
    by_cases hr : a ∈ S.right
    · exact ⟨a, Walk.start_mem_support _, mem_inter.mpr ⟨ha, hr⟩⟩
    have next : b ∈ S.left := by
      by_contra n
      exact S.noncross ha hr ((S.covers b).resolve_left n) n e
    obtain ⟨v, hv, hs⟩ := ih next hb
    exact ⟨v, List.mem_cons_of_mem _ hv, hs⟩

omit [DecidableEq V] in
/-- The shortest retained subpath meets the left terminals first and the right terminals last. -/
theorem trim_terminals {L R : Finset V} {a b : V} (p : G.Walk a b)
    (ha : a ∈ L) (hb : b ∈ R) :
    ∃ a' ∈ L, ∃ b' ∈ R, ∃ q : G.Walk a' b',
      q.IsPath ∧ q.support ⊆ p.support ∧
      (∀ x ∈ q.support, x ∈ L → x = a') ∧ (∀ x ∈ q.support, x ∈ R → x = b') := by
  classical
  let valid (n : ℕ) := ∃ a' ∈ L, ∃ b' ∈ R, ∃ q : G.Walk a' b',
    q.IsPath ∧ q.support ⊆ p.support ∧ q.length = n
  have existsValid : ∃ n, valid n :=
    ⟨p.toPath.val.length, a, ha, b, hb, p.toPath, p.toPath.property,
      p.support_toPath_subset_support, rfl⟩
  obtain ⟨a', ma, b', mb, q, hq, sub, hlen⟩ := Nat.find_spec existsValid
  refine ⟨a', ma, b', mb, q, hq, sub, ?_, ?_⟩
  · intro x hx hL
    by_contra ne
    have s := length_dropUntil_lt_length hx ne
    have m := Nat.find_min' existsValid
      ⟨x, hL, b', mb, q.dropUntil x hx, hq.dropUntil hx,
        (fun _ hm => sub (q.support_dropUntil_subset_support hx hm)), rfl⟩
    omega
  · intro x hx hR
    by_contra ne
    have s := length_takeUntil_lt_length hx ne
    have m := Nat.find_min' existsValid
      ⟨a', ma, x, hR, q.takeUntil x hx, hq.takeUntil hx,
        (fun _ hm => sub (q.support_takeUntil_subset_support hx hm)), rfl⟩
    omega

theorem trimmed_between {S T : Separation G} (ord : S.Before T)
    {a b : V} (p : G.Walk a b) (ha : a ∈ S.left) (hb : b ∈ T.right)
    (onlyLeft : ∀ v ∈ p.support, v ∈ S.left → v = a)
    (onlyRight : ∀ v ∈ p.support, v ∈ T.right → v = b) :
    a ∈ S.middle ∧ b ∈ T.middle ∧ ∀ v ∈ p.support, v ∈ T.left ∧ v ∈ S.right := by
  obtain ⟨x, hx, hmid⟩ := S.hits_middle p ha (ord.2 hb)
  have he := onlyLeft x hx (mem_inter.mp hmid).1
  subst x
  obtain ⟨y, hy, hmid'⟩ := T.hits_middle p (ord.1 ha) hb
  have he := onlyRight y hy (mem_inter.mp hmid').2
  subst y
  refine ⟨hmid, hmid', fun v hv => ⟨?_, ?_⟩⟩
  · rcases T.covers v with hl | hr
    · exact hl
    · rw [onlyRight v hv hr]
      exact (mem_inter.mp hmid').1
  · rcases S.covers v with hl | hr
    · rw [onlyLeft v hv hl]
      exact (mem_inter.mp hmid).2
    · exact hr

/-- A separator of the terminal sets yields an intervening separation of no larger order. -/
theorem between_of_separator [Finite V] {S T : Separation G} (ord : S.Before T)
    {Z : Finset V} (sep : Separates G S.left T.right Z) :
    ∃ U, S.Before U ∧ U.Before T ∧ U.middle.card ≤ Z.card := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let K := (Z ∩ T.left) ∩ S.right
  have isolates : Separates G S.left T.right K := by
    intro a ha b hb p
    obtain ⟨a', hA, b', hB, q, _, sub, first, last⟩ := trim_terminals p ha hb
    obtain ⟨_, _, domain⟩ := trimmed_between ord q hA hB first last
    obtain ⟨x, hq, hx⟩ := sep a' hA b' hB q
    have hloc := domain x hq
    exact ⟨x, sub hq, mem_inter.mpr ⟨mem_inter.mpr ⟨hx, hloc.1⟩, hloc.2⟩⟩
  let reached (v : V) := ∃ a ∈ S.left, ∃ q : G.Walk a v, ∀ x ∈ q.support, x ∉ K
  let reach : Finset V := univ.filter reached
  have reach_mem (v : V) : v ∈ reach ↔ reached v := by simp [reach]
  have hdis : Disjoint reach K := by
    refine disjoint_left.mpr fun v hv hK => ?_
    obtain ⟨a, _, q, avoids⟩ := (reach_mem v).mp hv
    exact avoids v q.end_mem_support hK
  have hR : Disjoint reach T.right := by
    refine disjoint_left.mpr fun v hv hT => ?_
    obtain ⟨a, ha, q, avoids⟩ := (reach_mem v).mp hv
    obtain ⟨x, hx, hK⟩ := isolates a ha v hT q
    exact avoids x hx hK
  let U : Separation G :=
    { left := reach ∪ K
      right := reachᶜ
      covers := fun v => by
        by_cases hn : v ∈ reach
        · exact Or.inl (mem_union_left _ hn)
        · exact Or.inr (mem_compl.mpr hn)
      noncross := by
        intro a b _ ha _ hb e
        have hmem : a ∈ reach := by simpa using ha
        obtain ⟨x, hx, q, avoids⟩ := (reach_mem a).mp hmem
        apply hb
        refine mem_union_left _ ((reach_mem b).mpr ⟨x, hx, q.concat e, ?_⟩)
        intro w hw hK
        rw [support_concat, List.mem_append, List.mem_singleton] at hw
        rcases hw with h | rfl
        · exact avoids w h hK
        · exact hb (mem_union_right _ hK) }
  have subK : K ⊆ Z := inter_subset_left.trans inter_subset_left
  have middle : U.middle = K := by
    ext v
    simp only [U, middle, mem_inter, mem_union, mem_compl]
    constructor
    · exact fun ⟨hr, hn⟩ => hr.resolve_left hn
    · exact fun h => ⟨Or.inr h, fun r => disjoint_left.mp hdis r h⟩
  refine ⟨U, ⟨?_, ?_⟩, ⟨?_, ?_⟩, middle ▸ card_le_card subK⟩
  · intro v hv
    by_cases hk : v ∈ K
    · exact mem_union_right _ hk
    · exact mem_union_left _ ((reach_mem v).mpr
        ⟨v, hv, Walk.nil, fun x hxs => by
          simp only [support_nil, List.mem_singleton] at hxs
          exact hxs ▸ hk⟩)
  · intro v hv
    by_contra hn
    have hL : v ∈ S.left := (S.covers v).resolve_right hn
    have hk : v ∉ K := fun h => hn (mem_inter.mp h).2
    apply (mem_compl.mp hv)
    exact (reach_mem v).mpr ⟨v, hL, Walk.nil, fun x hx => by
      simp only [support_nil, List.mem_singleton] at hx
      exact hx ▸ hk⟩
  · intro v hv
    rcases mem_union.mp hv with r | h
    · exact (T.covers v).resolve_right (disjoint_left.mp hR r)
    · exact (mem_inter.mp (mem_inter.mp h).1).2
  · exact fun _ hv => mem_compl.mpr (fun h => disjoint_left.mp hR h hv)

end Separation
end DoubleTreeMinors
