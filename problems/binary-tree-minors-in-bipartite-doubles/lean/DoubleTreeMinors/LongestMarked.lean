import DoubleTreeMinors.TreeBranches

/-! # Maximal marked paths of a finite tree -/

open SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors

variable {I : Type*} {T : SimpleGraph I} {a b : I}

/-- Every directed edge of an actual tree walk satisfies the marking. -/
def Marked (A : I → I → Prop) (p : T.Walk a b) : Prop :=
  ∀ d ∈ p.darts, A d.fst d.snd

namespace Marked

lemma nil (A : I → I → Prop) (a : I) : Marked A (Walk.nil : T.Walk a a) := by
  simp [Marked]

lemma concat {A : I → I → Prop} {p : T.Walk a b} {c : I} (h : Marked A p)
    (e : T.Adj b c) (mark : A b c) : Marked A (p.concat e) := by
  intro d hd
  rw [darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hd
  rcases hd with old | rfl
  · exact h _ old
  · exact mark

lemma cons {A : I → I → Prop} {p : T.Walk a b} {c : I} (h : Marked A p)
    (e : T.Adj c a) (mark : A c a) : Marked A (p.cons e) := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl | old
  · exact mark
  · exact h _ old

lemma getVert {A : I → I → Prop} {p : T.Walk a b} (h : Marked A p)
    {i : ℕ} (hi : i < p.length) : A (p.getVert i) (p.getVert (i + 1)) := by
  have inDarts : i < p.darts.length := p.length_darts.symm ▸ hi
  have hit := h _ (List.getElem_mem (l := p.darts) inDarts)
  rw [darts_getElem_eq_getVert] at hit
  exact hit

/-- Maximal length is attained among simple paths satisfying any prescribed marking. -/
lemma exists_longest [Finite I] {A : I → I → Prop}
    (start : ∃ a b : I, ∃ p : T.Walk a b, p.IsPath ∧ Marked A p) :
    ∃ a b : I, ∃ p : T.Walk a b, p.IsPath ∧ Marked A p ∧
      ∀ a' b' : I, ∀ p' : T.Walk a' b', p'.IsPath → Marked A p' → p'.length ≤ p.length := by
  let : Fintype I := Fintype.ofFinite I
  let lengths := {n | ∃ a b : I, ∃ p : T.Walk a b, p.IsPath ∧ Marked A p ∧ p.length = n}
  have finite : lengths.Finite := (Set.finite_le_nat (Fintype.card I)).subset
    (fun n ⟨_, _, _, hp, _, hn⟩ => hn ▸ hp.length_lt.le)
  obtain ⟨a, b, p, hp, ha⟩ := start
  obtain ⟨_, ⟨⟨x, y, q, hq, hqa, _⟩, hm⟩⟩ :=
    finite.exists_maximal ⟨p.length, a, b, p, hp, ha, rfl⟩
  refine ⟨x, y, q, hq, hqa, fun a' b' p' hp' ha' => ?_⟩
  have := hm ⟨a', b', p', hp', ha', Eq.refl p'.length⟩
  omega

end Marked

end DoubleTreeMinors
