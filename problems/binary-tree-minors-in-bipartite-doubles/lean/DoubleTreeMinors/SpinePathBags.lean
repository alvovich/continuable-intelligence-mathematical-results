import DoubleTreeMinors.TreeSpine
import Mathlib.Data.Sigma.Order
import Mathlib.Data.Fintype.Sigma

/-! # Combining local width bounds in the order of an actual index-tree path -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors.TreeBags

variable {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I}
variable [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable (D : TreeBags G T)

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
private theorem bag_interval_along {a b : I} (p : T.Walk a b) (simple : p.IsPath)
    {ρ σ τ : Fin (p.length + 1)} (h1 : ρ ≤ σ) (h2 : σ ≤ τ)
    {v : V} (left : v ∈ D.bag (p.getVert ρ.val)) (right : v ∈ D.bag (p.getVert τ.val)) :
    v ∈ D.bag (p.getVert σ.val) := by
  have h₁ : ρ.val ≤ σ.val := h1
  have h₂ : σ.val ≤ τ.val := h2
  let q := (p.drop ρ.val).take (τ.val - ρ.val)
  have endPos : (p.drop ρ.val).getVert (τ.val - ρ.val) = p.getVert τ.val := by
    rw [p.drop_getVert, Nat.add_sub_of_le (h₁.trans h₂)]
  let r := q.copy rfl endPos
  have hq : r.IsPath := (isPath_copy _ _ _).mpr ((simple.drop _).take _)
  have inQ : p.getVert σ.val ∈ r.support := by
    rw [support_copy]
    have eq : q.getVert (σ.val - ρ.val) = p.getVert σ.val := by
      change ((p.drop ρ.val).take (τ.val - ρ.val)).getVert (σ.val - ρ.val) = _
      rw [take_getVert, min_eq_right (Nat.sub_le_sub_right h₂ _), p.drop_getVert,
        Nat.add_sub_of_le h₁]
    exact eq ▸ q.getVert_mem_support (σ.val - ρ.val)
  exact D.interval r hq left right _ inQ

/-- Low-width private regions along the spine give the exact additive global width. -/
theorem pathwidth_from_spine {x y : I} (p : T.Walk x y) (simple : p.IsPath) {w k : ℕ}
    (cap : ∀ q, (D.bag q).card ≤ w + 1)
    (low : ∀ q ∈ p.support.toFinset, ∀ z ∈ offshoots (T := T) p.support.toFinset q,
      HasPathwidthAtMost (G.induce (D.privateHost z q : Set V)) k) :
    HasPathwidthAtMost G (k + (w + 1)) := by
  classical
  let S := p.support.toFinset
  let node (i : Fin (p.length + 1)) := p.getVert i.val
  have has_node (i : Fin (p.length + 1)) : node i ∈ S :=
    List.mem_toFinset.mpr (p.getVert_mem_support i.val)
  have node_inj : Function.Injective node := by
    intro i j eq
    apply Fin.ext
    exact simple.getVert_injOn (show i.val ≤ p.length by omega)
      (show j.val ≤ p.length by omega) eq
  have node_surj (q : I) (hq : q ∈ S) : ∃ i, node i = q := by
    obtain ⟨i, he, hin⟩ := mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hq)
    exact ⟨⟨i, Nat.lt_succ_of_le hin⟩, he⟩
  have conn : RegionConnected T S := by
    apply RegionConnected.from_induce
    have eq : (S : Set I) = {q | q ∈ p.support} := by
      ext q
      exact List.mem_toFinset
    rw [eq]
    exact p.connected_induce_support
  have localFits (i : Fin (p.length + 1)) :=
    D.zone_bags conn (has_node i) k (low (node i) (has_node i))
  choose length bags localCap hasCore using localFits
  let J := Σₗ i : Fin (p.length + 1), Fin (length i + 1)
  let bag (i : J) : Finset V := (bags i.1).bag i.2
  have plan (i : I) : ∃ j, D.bag i ⊆ D.zone S (node j) := by
    obtain ⟨q, hq, sub⟩ := D.index_has_zone conn i
    obtain ⟨j, hj⟩ := node_surj q hq
    exact ⟨j, hj.symm ▸ sub⟩
  have first_le {a b : J} (h : a ≤ b) : a.1 ≤ b.1 := by
    rcases (Sigma.Lex.le_def.mp h) with lt | ⟨eq, _⟩
    · exact lt.le
    · exact eq.le
  have same_le {i : Fin (p.length + 1)} {a b : Fin (length i + 1)}
      (h : @LE.le (Σₗ j : Fin (p.length + 1), Fin (length j + 1))
        Sigma.Lex.LE ⟨i, a⟩ ⟨i, b⟩) : a ≤ b := by
    rcases (Sigma.Lex.le_def.mp h) with lt | ⟨eq, he⟩
    · exact (lt_irrefl _ lt).elim
    · simpa using he
  let E : PathBags (I := J) G :=
    { bag := bag
      covers := fun v => by
        obtain ⟨i, hi⟩ := D.covers v
        obtain ⟨j, hs⟩ := plan i
        obtain ⟨r, hr⟩ := (bags j).covers v (hs hi)
        exact ⟨⟨j, r⟩, hr⟩
      edge := fun e => by
        obtain ⟨i, hi, hj⟩ := D.edge e
        obtain ⟨j, hs⟩ := plan i
        obtain ⟨r, ha, hb⟩ := (bags j).edge (hs hi) (hs hj) e
        exact ⟨⟨j, r⟩, ha, hb⟩
      interval := by
        rintro v ⟨i, a⟩ ⟨j, b⟩ ⟨l, c⟩ hi hj ha hc
        have h₁ : i ≤ j := first_le hi
        have h₂ : j ≤ l := first_le hj
        by_cases eq : i = l
        · have ej : i = j := le_antisymm h₁ (eq ▸ h₂)
          subst j
          subst l
          exact (bags i).interval (same_le hi) (same_le hj) ha hc
        · have d := D.zone_inter conn (has_node i) (has_node l) (node_inj.ne eq)
            ((bags i).sub _ ha) ((bags l).sub _ hc)
          have vCore := D.bag_interval_along p simple h₁ h₂ d.1 d.2
          exact hasCore j b vCore }
  let : Fintype J := Fintype.ofFinite J
  let e : Fin (Fintype.card J) ≃o J := Fintype.orderIsoFinOfCardEq J rfl
  let result : PathBags (I := Fin (Fintype.card J)) G :=
    { bag := fun i => E.bag (e i)
      covers := fun v => by
        obtain ⟨i, hi⟩ := E.covers v
        exact ⟨e.symm i, by simpa using hi⟩
      edge := fun edge => by
        obtain ⟨i, hi, hj⟩ := E.edge edge
        exact ⟨e.symm i, by simpa using hi, by simpa using hj⟩
      interval := fun hij hjk hi hk => E.interval (e.monotone hij) (e.monotone hjk) hi hk }
  refine ⟨_, result, fun i => ?_⟩
  have h := localCap (e i).1 (e i).2
  have hw := cap (node (e i).1)
  change (bag (e i)).card ≤ k + (w + 1) + 1
  change (bag (e i)).card ≤ k + 1 + (D.bag (node (e i).1)).card at h
  omega

end DoubleTreeMinors.TreeBags
