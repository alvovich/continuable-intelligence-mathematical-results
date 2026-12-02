import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic

/-! # Alternating lifts in a symmetric bipartite double -/

open SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors

universe u

variable {V : Type u}

/-- A vertex and its side in a symmetric bipartite double. -/
abbrev Copy (V : Type u) := V × Bool

private def copyToSum : Copy V → V ⊕ V
  | (v, false) => .inl v
  | (v, true) => .inr v

/-- The ordinary double cover together with its vertical matching. -/
def double (G : SimpleGraph V) : SimpleGraph (Copy V) :=
  G.bipartiteDoubleCover.comap copyToSum ⊔ (⊥ : SimpleGraph V) □ (⊤ : SimpleGraph Bool)

/-- Adjacency in the double with the matching is exactly the archived incidence relation. -/
theorem double_adj (G : SimpleGraph V) (a b : Copy V) :
    (double G).Adj a b ↔ a.2 ≠ b.2 ∧ (a.1 = b.1 ∨ G.Adj a.1 b.1) := by
  obtain ⟨u, s⟩ := a
  obtain ⟨v, t⟩ := b
  cases s <;> cases t <;>
    simp [double, copyToSum, SimpleGraph.comap_adj, SimpleGraph.boxProd_adj, or_comm]

variable {G : SimpleGraph V} {a b : V}

/-- The side after following a walk of a given length. -/
def endSide (n : ℕ) (side : Bool) : Bool :=
  Nat.rec id (fun _ next s => next (!s)) n side

lemma endSide_mod (n : ℕ) (side : Bool) :
    endSide n side = if n % 2 = 0 then side else !side := by
  induction n generalizing side with
  | zero => rfl
  | succ n ih =>
    change endSide n (!side) = if (n + 1) % 2 = 0 then side else !side
    rw [ih]
    split <;> split <;> simp_all <;> omega

lemma endSide_flip (n : ℕ) (side : Bool) : endSide n (!side) = !(endSide n side) := by
  rw [endSide_mod, endSide_mod]
  split <;> simp

lemma cross_adj {v w : V} (h : v = w ∨ G.Adj v w) (side : Bool) :
    (double G).Adj (v, side) (w, !side) := by
  exact (double_adj G _ _).mpr ⟨by change side ≠ !side; cases side <;> decide, h⟩

lemma matching_adj (v : V) (side : Bool) : (double G).Adj (v, side) (v, !side) := by
  exact cross_adj (Or.inl rfl) side

/-- The lift follows the base walk and changes sides at every edge. -/
noncomputable def lift (p : G.Walk a b) (side : Bool) :
    (double G).Walk (a, side) (b, endSide p.length side) :=
  Walk.rec (motive := fun a b p => (s : Bool) →
    (double G).Walk (a, s) (b, endSide p.length s))
    (fun _ => .nil)
    (fun h _ next s => .cons (cross_adj (Or.inr h) s) (next (!s))) p side

@[simp] lemma lift_length (p : G.Walk a b) (side : Bool) : (lift p side).length = p.length := by
  induction p generalizing side with
  | nil => rfl
  | cons h q ih =>
    change (lift q (!side)).length + 1 = q.length + 1
    rw [ih]

@[simp] lemma lift_projection (p : G.Walk a b) (side : Bool) :
    (lift p side).support.map Prod.fst = p.support := by
  induction p generalizing side with
  | nil => rfl
  | @cons a c b h q ih =>
    change a :: (lift q (!side)).support.map Prod.fst = a :: q.support
    rw [ih]

lemma lift_isPath {p : G.Walk a b} (hp : p.IsPath) (side : Bool) : (lift p side).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  have h := hp.support_nodup
  rw [← lift_projection p side] at h
  exact h.of_map _

lemma mem_lift_base {p : G.Walk a b} {side : Bool} {x : Copy V}
    (hx : x ∈ (lift p side).support) : x.1 ∈ p.support := by
  rw [← lift_projection p side]
  exact List.mem_map_of_mem hx

/-- The two lifts of a simple path have disjoint supports. -/
lemma lift_disjoint {p : G.Walk a b} (hp : p.IsPath) (side : Bool) :
    (lift p side).support.Disjoint (lift p (!side)).support := by
  induction p generalizing side with
  | @nil a =>
    change [(a, side)].Disjoint [(a, !side)]
    cases side <;> simp
  | @cons a c b h q ih =>
    have hn : a ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
    intro x hx hy
    change x ∈ (a, side) :: (lift q (!side)).support at hx
    change x ∈ (a, !side) :: (lift q (!(!side))).support at hy
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx
    · rcases hy with hhead | hy
      · cases side <;> simp at hhead
      · exact hn (mem_lift_base hy)
    · rcases hy with rfl | hy
      · exact hn (mem_lift_base hx)
      · exact ih hp.of_cons (!side) hx hy

/-- Every lifted copy occurs in one of the two lifts, exactly when its base vertex occurs. -/
lemma mem_lift_union (p : G.Walk a b) (side : Bool) (x : Copy V) :
    x ∈ (lift p side).support ∨ x ∈ (lift p (!side)).support ↔ x.1 ∈ p.support := by
  constructor
  · exact fun h => h.elim mem_lift_base mem_lift_base
  · induction p generalizing side with
    | @nil a =>
      rcases x with ⟨v, s⟩
      change v ∈ [a] → (v, s) ∈ [(a, side)] ∨ (v, s) ∈ [(a, !side)]
      simp only [List.mem_singleton]
      intro h
      subst v
      cases side <;> cases s <;> simp
    | @cons a c b h q ih =>
      change x.1 ∈ a :: q.support →
        x ∈ (a, side) :: (lift q (!side)).support ∨
        x ∈ (a, !side) :: (lift q (!(!side))).support
      simp only [List.mem_cons]
      rintro (ha | hq)
      · rcases x with ⟨v, s⟩
        dsimp at ha
        subst v
        cases side <;> cases s <;> simp
      · exact by simpa only [Bool.not_not] using (ih (!side) hq).imp Or.inr Or.inr

/-- The vertex set of a walk. -/
def vertices {W : Type*} {H : SimpleGraph W} {x y : W} (p : H.Walk x y) : Set W :=
  {v | v ∈ p.support}

/-- The vertex set with both endpoints removed. -/
def interior {W : Type*} {H : SimpleGraph W} {x y : W} (p : H.Walk x y) : Set W :=
  {v | v ∈ p.support ∧ v ≠ x ∧ v ≠ y}

/-- A branch piece consists of an edge or an even cycle of an allowed length. -/
def IsBranch (G : SimpleGraph V) (S : Set (Copy V)) (allowedLength : ℕ → Prop) : Prop :=
  (∃ (x y : Copy V), (double G).Adj x y ∧ S = {x, y}) ∨
  ∃ (x : Copy V) (cycle : (double G).Walk x x),
    cycle.IsCycle ∧ cycle.length % 2 = 0 ∧ allowedLength cycle.length ∧ S = vertices cycle

/-- Both copies of the support of a short path form a branch piece. -/
lemma branch_of_path {p : G.Walk a b} (hp : p.IsPath) (hl : p.length ≤ 2) :
    IsBranch G (Prod.fst ⁻¹' vertices p) (· ≤ 6) := by
  by_cases hn : p.Nil
  · cases hn
    left
    refine ⟨(a, false), (a, true), matching_adj a false, ?_⟩
    ext x
    rcases x with ⟨x, side⟩
    cases side <;> simp [vertices, Set.preimage, support_nil]
  · right
    let s := endSide p.length false
    let p₀ := lift p false
    let p₁ := (lift p true).copy rfl (congrArg (b, ·) (endSide_flip p.length false))
    let q₀ := p₀.concat (matching_adj b s)
    let q₁ := p₁.reverse.concat (matching_adj a true)
    have hp₀ : p₀.IsPath := lift_isPath hp false
    have hp₁ : p₁.IsPath := by simpa [p₁] using lift_isPath hp true
    have hs : p₀.support.Disjoint p₁.support := by
      rw [show p₁.support = (lift p true).support from support_copy ..]
      exact lift_disjoint hp false
    have hb : (b, !s) ∉ p₀.support := fun h => hs h p₁.end_mem_support
    have ha : (a, false) ∉ p₁.reverse.support := by
      rw [support_reverse, List.mem_reverse]
      exact fun h => hs p₀.start_mem_support h
    have hq₀ := hp₀.concat hb (matching_adj b s)
    have hq₁ := hp₁.reverse.concat ha (matching_adj a true)
    have hd : q₀.support.tail.Disjoint q₁.support.tail := by
      intro x hx hy
      have hx' := List.tail_subset _ hx
      have hy' := List.tail_subset _ hy
      simp only [q₀, q₁, support_concat, List.mem_append, List.mem_singleton,
        support_reverse, List.mem_reverse] at hx' hy'
      rcases hx' with hx' | rfl
      · rcases hy' with hy' | rfl
        · exact hs hx' hy'
        · exact (List.nodup_cons.mp
            (q₀.cons_tail_support ▸ hq₀.support_nodup)).1 hx
      · exact (List.nodup_cons.mp
          (q₁.cons_tail_support ▸ hq₁.support_nodup)).1 hy
    have hn' : 0 < p.length := not_nil_iff_lt_length.mp hn
    have hq₀len : q₀.length = p.length + 1 := by
      simp [q₀, p₀, length_concat]
    have hq₁len : q₁.length = p.length + 1 := by
      simp [q₁, p₁, length_concat]
    refine ⟨(a, false), q₀.append q₁, hq₀.isCycle_append hq₁ hd (Or.inl ?_), ?_, ?_, ?_⟩
    · change 1 < q₀.length
      omega
    · rw [length_append, hq₀len, hq₁len]
      omega
    · rw [length_append, hq₀len, hq₁len]
      omega
    · ext x
      change x.1 ∈ p.support ↔ x ∈ (q₀.append q₁).support
      rw [mem_support_append_iff]
      have hu : x ∈ p₀.support ∨ x ∈ p₁.support ↔ x.1 ∈ p.support := by
        rw [show p₁.support = (lift p true).support from support_copy ..]
        exact mem_lift_union p false x
      have hb₁ := p₁.end_mem_support
      have ha₀ := p₀.start_mem_support
      simp only [q₀, q₁, support_concat, List.mem_append, List.mem_singleton,
        support_reverse, List.mem_reverse]
      grind

end DoubleTreeMinors
