import TreeSlides.Statement

/-!
# The valve tree for `k = 3`

Two chains of valves are hung at the ends of a path `c0 c1 c2`; `c3` is a leaf at `c1`. Valve `a` of
the side `s` has the vertices `n s a 0` (on the spine) with the leaves `n s a 1, n s a 2`, then the
next three vertices `n s a 3, n s a 5, n s a 6` of the spine, and a leaf `n s a 4` at `n s a 3`.
-/

set_option autoImplicit false

namespace TreeSlides

namespace Valve3

/-- the vertices -/
abbrev VV (K : ℕ) : Type := Fin 4 ⊕ (Bool × Fin K × Fin 7)

variable {K : ℕ}

abbrev c (i : Fin 4) : VV K := Sum.inl i

abbrev n (s : Bool) (a : Fin K) (l : Fin 7) : VV K := Sum.inr (s, a, l)

/-- the end of the center path on the side `s` -/
def cend (s : Bool) : VV K := if s then c 2 else c 0

/-- the spine vertex before valve `a` -/
def pred (s : Bool) (a : Fin K) : VV K :=
  if h : a.1 = 0 then cend s else n s ⟨a.1 - 1, by omega⟩ 6

/-- the parent of a vertex; the root is `c 1` -/
def par : VV K → VV K
  | Sum.inl _ => c 1
  | Sum.inr (s, a, l) =>
    if l = 0 then pred s a else if l = 1 then n s a 0 else if l = 2 then n s a 0
    else if l = 3 then n s a 0 else if l = 4 then n s a 3 else if l = 5 then n s a 3 else n s a 5

/-- child and parent -/
inductive E : VV K → VV K → Prop
  | c0 : E (c 0) (c 1)
  | c2 : E (c 2) (c 1)
  | c3 : E (c 3) (c 1)
  | z (s : Bool) (a : Fin K) : E (n s a 0) (pred s a)
  | q1 (s : Bool) (a : Fin K) : E (n s a 1) (n s a 0)
  | q2 (s : Bool) (a : Fin K) : E (n s a 2) (n s a 0)
  | x (s : Bool) (a : Fin K) : E (n s a 3) (n s a 0)
  | h (s : Bool) (a : Fin K) : E (n s a 4) (n s a 3)
  | y (s : Bool) (a : Fin K) : E (n s a 5) (n s a 3)
  | w (s : Bool) (a : Fin K) : E (n s a 6) (n s a 5)

theorem pred_cases (s : Bool) (a : Fin K) : (a.1 = 0 ∧ pred s a = cend s) ∨
    ∃ b : Fin K, b.1 + 1 = a.1 ∧ pred s a = n s b 6 := by
  unfold pred
  by_cases h : a.1 = 0
  · left; exact ⟨h, by rw [dif_pos h]⟩
  · right
    refine ⟨⟨a.1 - 1, by omega⟩, by simp only; omega, by rw [dif_neg h]⟩

theorem cend_cases (s : Bool) : (cend s : VV K) = c 0 ∨ (cend s : VV K) = c 2 := by
  cases s <;> simp [cend]

theorem pred_ne_c1 (s : Bool) (a : Fin K) : pred s a ≠ c 1 := by
  rcases pred_cases s a with ⟨_, h⟩ | ⟨b, _, h⟩ <;> rw [h]
  · rcases cend_cases (K := K) s with h | h <;> rw [h] <;> simp
  · simp

def rk : VV K → ℕ
  | Sum.inl i => if i = 1 then 0 else 1
  | Sum.inr (_, a, l) => 2 + 7 * a.1 + (if l = 0 then 0 else if l = 1 then 1 else if l = 2 then 1
      else if l = 3 then 1 else if l = 4 then 2 else if l = 5 then 2 else 3)

theorem E.rk_lt {u v : VV K} (h : E u v) : rk v < rk u := by
  cases h with
  | z s a =>
    rcases pred_cases s a with ⟨h0, h⟩ | ⟨b, hb, h⟩ <;> rw [h]
    · rcases cend_cases (K := K) s with h | h <;> rw [h] <;> simp [rk] <;> omega
    · simp only [rk]; simp; omega
  | _ => simp [rk]

theorem E.par_eq {u v : VV K} (h : E u v) : v = par u := by
  cases h <;> simp [par]

theorem E.ne_root {u v : VV K} (h : E u v) : u ≠ c 1 := by
  rintro rfl
  have := h.rk_lt
  simp [rk] at this

theorem exists_E (u : VV K) (hu : u ≠ c 1) : E u (par u) := by
  rcases u with i | ⟨s, a, l⟩
  · fin_cases i
    · exact E.c0
    · exact absurd rfl hu
    · exact E.c2
    · exact E.c3
  · fin_cases l
    · exact E.z s a
    · exact E.q1 s a
    · exact E.q2 s a
    · exact E.x s a
    · exact E.h s a
    · exact E.y s a
    · exact E.w s a

/-- the tree -/
def G (K : ℕ) : SimpleGraph (VV K) where
  Adj u v := E u v ∨ E v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with h | h <;> exact lt_irrefl _ h.rk_lt⟩

theorem card_VV : Fintype.card (VV K) = 4 + 14 * K := by
  simp [VV]; ring

theorem reach_root : ∀ (m : ℕ) (u : VV K), rk u ≤ m → (G K).Reachable u (c 1) := by
  intro m
  induction m with
  | zero =>
    intro u hu
    by_cases h : u = c 1
    · rw [h]
    · have := (exists_E u h).rk_lt; omega
  | succ m ih =>
    intro u hu
    by_cases h : u = c 1
    · rw [h]
    · have hE := exists_E u h
      have hlt := hE.rk_lt
      have h1 : (G K).Adj u (par u) := Or.inl hE
      exact h1.reachable.trans (ih _ (by omega))

theorem isTree : (G K).IsTree := by
  have hc : (G K).Connected := by
    have : Nonempty (VV K) := ⟨c 1⟩
    exact ⟨fun u v => (reach_root _ u le_rfl).trans (reach_root _ v le_rfl).symm⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  let f : {u : VV K // u ≠ c 1} → (G K).edgeSet := fun u =>
    ⟨s(u.1, par u.1), (SimpleGraph.mem_edgeSet _).2 (Or.inl (exists_E u.1 u.2))⟩
  have hf : Function.Surjective f := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases he with h | h
      · exact ⟨⟨u, h.ne_root⟩, Subtype.ext (by simp only [f]; rw [← h.par_eq])⟩
      · exact ⟨⟨v, h.ne_root⟩, Subtype.ext (by simp only [f]; rw [← h.par_eq, Sym2.eq_swap])⟩
  have h1 := Nat.card_le_card_of_surjective f hf
  have h2 : Nat.card {u : VV K // u ≠ c 1} + 1 = Nat.card (VV K) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    have : 0 < Fintype.card (VV K) := Fintype.card_pos_iff.2 ⟨c 1⟩
    simp only [Fintype.card_subtype_eq]
    omega
  omega

/-- A `3`-PVC meets every path on three vertices. -/
theorem tok_of {V : Type} {H : SimpleGraph V} {S : Finset V} (h : IsPVC H 3 S) {a b c : V}
    (h1 : H.Adj a b) (h2 : H.Adj b c) (hac : a ≠ c) : a ∈ S ∨ b ∈ S ∨ c ∈ S := by
  have hp : (SimpleGraph.Walk.cons h1 (.cons h2 .nil)).IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [hac, h1.ne, h2.ne]
  obtain ⟨x, hx, hS⟩ := h _ _ _ hp rfl
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> simp [hS]

/-- the only possible free neighbour -/
def mate : VV K → VV K
  | Sum.inl i => if i = 1 then c 3 else if i = 3 then c 1 else c i
  | Sum.inr (s, a, l) => if l = 0 then n s a 2 else if l = 2 then n s a 0 else if l = 3 then n s a 4
    else if l = 4 then n s a 3 else if l = 5 then n s a 6 else if l = 6 then n s a 5 else n s a l

/-- every spine vertex `n s a 0` is occupied or protected, and so on -/
structure Safe (S : Finset (VV K)) : Prop where
  z : ∀ s a, n s a 0 ∈ S ∨ (n s a 1 ∈ S ∧ pred s a ∈ S ∧ n s a 3 ∈ S)
  x : ∀ s a, n s a 3 ∈ S ∨ n s a 5 ∈ S
  c : c 1 ∈ S ∨ (c 0 ∈ S ∧ c 2 ∈ S)

theorem Safe.edge {S : Finset (VV K)} (hS : Safe S) {u v : VV K} (h : E u v) (hu : u ∉ S)
    (hv : v ∉ S) : u = mate v ∧ v = mate u := by
  cases h with
  | c0 => have := hS.c; tauto
  | c2 => have := hS.c; tauto
  | z s a => have := hS.z s a; tauto
  | q1 s a => have := hS.z s a; tauto
  | x s a => have := hS.z s a; tauto
  | y s a => have := hS.x s a; tauto
  | _ => simp [mate]

theorem Safe.pvc {S : Finset (VV K)} (hS : Safe S) : IsPVC (G K) 3 S := by
  have key : ∀ u v, (G K).Adj u v → u ∉ S → v ∉ S → u = mate v ∧ v = mate u := by
    intro u v h hu hv
    rcases h with h | h
    · exact hS.edge h hu hv
    · exact (hS.edge h hv hu).symm
  intro u v p hp hl
  by_contra hno
  push Not at hno
  match p, hp, hl, hno with
  | .cons h1 (.cons h2 .nil), hp, _, hno =>
    have hn := hp.support_nodup
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    have e1 := (key _ _ h1 (hno _ (by simp)) (hno _ (by simp))).1
    have e2 := (key _ _ h2 (hno _ (by simp)) (hno _ (by simp))).2
    exact hn.1.2 (e1.trans e2.symm)
  | .nil, _, hl, _ => simp at hl
  | .cons _ .nil, _, hl, _ => simp at hl
  | .cons _ (.cons _ (.cons _ _)), _, hl, _ =>
    simp only [SimpleGraph.Walk.length_cons] at hl; omega

end Valve3

end TreeSlides
