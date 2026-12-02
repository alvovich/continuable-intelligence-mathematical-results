import ArborescenceDistances.SmallSource

/-! # Monotone shortest paths on original loopless simple inputs with small SCCs -/

namespace ArborescenceDistances

open Finset

namespace Digraph
variable {A V : Type*} {b : ℕ} [DecidableEq A] [DecidableEq V] [Fintype V]
variable (D : Digraph V A b)

omit [Fintype V] in
private theorem all_mem_iff_at_head {k : ℕ} {fixed : Option V}
    (p : ∀ c, D.LocalState k fixed c) (a : A) :
    a ∈ D.assemble (fun c => (p c).1) ↔ a ∈ (p (D.block (D.head a))).1 := by
  rw [D.mem_assemble]
  constructor
  · rintro ⟨c, h⟩
    have eq := D.local_feasible_supported (p c).2 a h
    subst c
    exact h
  · intro h
    exact ⟨_, h⟩

omit [Fintype V] in
/-- Transport a single target-directed product step to the original arc identifiers. -/
private theorem assemble_toward {k : ℕ} {fixed : Option V}
    (t s u : ∀ c, D.LocalState k fixed c)
    (h : ProductEdge (fun c (x y : D.LocalState k fixed c) =>
      TowardExchange (t c).1 x.1 y.1) s u) :
    TowardExchange (D.assemble fun c => (t c).1) (D.assemble fun c => (s c).1)
      (D.assemble fun c => (u c).1) := by
  obtain ⟨c, ⟨a, ha, e, he, hswap⟩, hsame⟩ := h
  obtain ⟨has, hat⟩ := mem_sdiff.mp ha
  obtain ⟨het, hes⟩ := mem_sdiff.mp he
  have hca := D.local_feasible_supported (s c).2 a has
  have hce := D.local_feasible_supported (t c).2 e het
  have swap_at (j : A)
      (hcj : D.block (D.head j) = c) :
      j ∈ D.assemble (fun i => (u i).1) ↔
        j = e ∨ j ≠ a ∧ j ∈ D.assemble (fun i => (s i).1) := by
    rw [D.all_mem_iff_at_head, D.all_mem_iff_at_head, hcj, hswap, mem_insert, mem_erase]
  refine ⟨a, ?_, e, ?_, ?_⟩
  · rw [mem_sdiff, D.all_mem_iff_at_head, D.all_mem_iff_at_head, hca]
    exact ⟨has, hat⟩
  · rw [mem_sdiff, D.all_mem_iff_at_head, D.all_mem_iff_at_head, hce]
    exact ⟨het, hes⟩
  · ext j
    rw [mem_insert, mem_erase]
    by_cases hj : D.block (D.head j) = c
    · exact swap_at j hj
    · have hae : j ≠ a := fun heq => hj (heq.symm ▸ hca)
      have hee : j ≠ e := fun heq => hj (heq.symm ▸ hce)
      rw [D.all_mem_iff_at_head, D.all_mem_iff_at_head, hsame _ hj]
      simpa only [hee, false_or] using
        (show j ∈ (u (D.block (D.head j))).1 ↔
          j ≠ a ∧ j ∈ (u (D.block (D.head j))).1 from
          ⟨fun h => ⟨hae, h⟩, And.right⟩)

omit [Fintype V] in
private theorem split_sdiff_card {k : ℕ} {fixed : Option V}
    (S T : InputState D.tail D.head k fixed) :
      ∑ c, ((D.inputSplit k fixed S c).1 \ (D.inputSplit k fixed T c).1).card =
        (S.1 \ T.1).card := by
  simp only [D.inputSplit_val]
  have eqn (c : Fin (b+1)) :
      S.1.filter (fun a => D.block (D.head a) = c) \ T.1.filter (fun a => D.block (D.head a) = c) =
        (S.1 \ T.1).filter (fun a => D.block (D.head a) = c) := by
    ext a
    simp only [mem_filter, mem_sdiff]
    tauto
  simp_rw [eqn]
  simpa only [Function.comp_apply, mem_univ, filter_true] using sum_card_fiberwise_eq_card_filter
    (S.1 \ T.1) (univ : Finset (Fin (b + 1))) (D.block ∘ D.head)

/-- Genuinely target-directed walks glue and retain the minimum global length. -/
theorem small_monotone_of_blocks {k : ℕ} {fixed : Option V} (hk : 0 < k)
    (simple : SimpleInput D.tail D.head)
    (small : ∀ c, Fintype.card {v // D.block v = c} ≤ k + 1)
    (S T : InputState D.tail D.head k fixed) :
    Walk (fun u v : InputState D.tail D.head k fixed => TowardExchange T.1 u.1 v.1)
      (S.1 \ T.1).card S T ∧
    routeDistance (fun u v : InputState D.tail D.head k fixed => Exchange u.1 v.1) S T =
      (↑(S.1 \ T.1).card : ℕ∞) := by
  let split := D.inputSplit k fixed
  let edge c (x y : D.LocalState k fixed c) := TowardExchange (split T c).1 x.1 y.1
  have block_walk (c : Fin (b + 1)) :
      Walk (edge c) ((split S c).1 \ (split T c).1).card (split S c) (split T c) := by
    by_cases hz : c = 0
    · subst c
      obtain ⟨v, hv⟩ := D.nonemptyBlock 0
      have root (r : V) (hr : fixed = some r) : D.block r = 0 := by
        obtain ⟨pieces, _, trees⟩ := S.2
        obtain ⟨w, allowed, tree⟩ := trees ⟨0, hk⟩
        rw [← allowed r hr]
        exact D.input_root_in_zero tree
      exact D.small_source_monotone ⟨v, hv⟩ root simple (small _) (split S _) (split T _)
    · exact (D.small_nonsource_monotone hz simple (small c) (split S c) (split T c)).1
  have prod : Walk (ProductEdge edge) (S.1 \ T.1).card (split S) (split T) :=
    product_walk_iff.mpr ⟨_, D.split_sdiff_card S T, block_walk⟩
  have unassemble (p : ∀ c, D.LocalState k fixed c) :
      (split.symm p).1 = D.assemble fun c => (p c).1 := rfl
  have mapped := prod.map
    (edge' := fun x y => TowardExchange (split.symm (split T)).1 x.1 y.1)
    split.symm (fun {x y} h => by
      rw [unassemble, unassemble, unassemble]
      exact D.assemble_toward (split T) x y h)
  have mono : Walk (fun u v : InputState D.tail D.head k fixed => TowardExchange T.1 u.1 v.1)
      (S.1 \ T.1).card S T := by
    simpa only [Equiv.symm_apply_apply] using mapped
  exact ⟨mono, routeDistance_eq_natCast (shortest_of_toward_walk mono rfl)⟩

end Digraph

variable {A V : Type*} [DecidableEq A] [DecidableEq V] [Finite V] [Nonempty V]

/-- The small-component shortest-exchange formula for the original finite digraph,
for both root conventions and with every step drawn from the endpoint differences. -/
theorem input_small_simple_monotone (tail head : A → V) {k : ℕ} {fixed : Option V} (hk : 0 < k)
    (simple : SimpleInput tail head)
    (small : ∀ v : V,
      Nat.card {u : V // FullReaches tail head u v ∧ FullReaches tail head v u} ≤ k + 1)
    (S T : InputState tail head k fixed) :
    Walk (fun u v : InputState tail head k fixed => TowardExchange T.1 u.1 v.1)
      (S.1 \ T.1).card S T ∧
    routeDistance (fun u v : InputState tail head k fixed => Exchange u.1 v.1) S T =
      (↑(S.1 \ T.1).card : ℕ∞) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨b, D, rfl, rfl, fibers⟩ := exists_ordered_scc_digraph tail head
  apply D.small_monotone_of_blocks hk simple ?_ S T
  intro c
  obtain ⟨v, hv⟩ := D.nonemptyBlock c
  have e : {u // D.block u = c} ≃
      {u : V // FullReaches D.tail D.head u v ∧ FullReaches D.tail D.head v u} :=
    Equiv.subtypeEquivRight fun u => hv ▸ fibers u v
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e]
  exact small v

end ArborescenceDistances
