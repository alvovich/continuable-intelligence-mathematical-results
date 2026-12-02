import ModularFlowLifting.Direct
import Mathlib.Logic.Equiv.Fin.Rotate

open scoped BigOperators

namespace ModularFlowLifting

inductive Hub
  | upper | even | lower
  deriving DecidableEq

instance : Fintype Hub where
  elems := {.upper, .even, .lower}
  complete := by intro h; cases h <;> simp

abbrev Cell (k : ℕ) := Fin (k + k)
abbrev Outer (k : ℕ) := Cell k × Bool
abbrev Vertex (k : ℕ) := Outer k ⊕ Hub
abbrev Edge (k : ℕ) := Outer k ⊕ Outer k

variable {k : ℕ}

def nextOuter (k : ℕ) : Equiv.Perm (Outer k) where
  toFun p := if p.2 then (finRotate (k + k) p.1, false) else (p.1, true)
  invFun p := if p.2 then (p.1, false) else ((finRotate (k + k)).symm p.1, true)
  left_inv := by rintro ⟨i, b⟩; cases b <;> simp only [Bool.false_eq_true, if_false, if_true,
    Equiv.symm_apply_apply]
  right_inv := by rintro ⟨i, b⟩; cases b <;> simp only [Bool.false_eq_true, if_false, if_true,
    Equiv.apply_symm_apply]

def group (p : Outer k) : Hub :=
  if p.2 then (if p.1.val < k then .upper else .lower) else .even

def graph (k : ℕ) : OrientedGraph (Vertex k) (Edge k) where
  tail := Sum.elim Sum.inl Sum.inl
  head := Sum.elim (Sum.inl ∘ nextOuter k) (Sum.inr ∘ group)

def outerEdges (k : ℕ) : Finset (Edge k) := Finset.univ.map Function.Embedding.inl

@[simp] theorem mem_outerEdges_inl (p : Outer k) : Sum.inl p ∈ outerEdges k := by
  simp [outerEdges]

@[simp] theorem not_mem_outerEdges_inr (p : Outer k) : Sum.inr p ∉ outerEdges k := by
  simp [outerEdges]

theorem outerEdges_nonempty (hk : 0 < k) : (outerEdges k).Nonempty :=
  ⟨Sum.inl (⟨0, by omega⟩, false), mem_outerEdges_inl _⟩

theorem boundary_outer (x : Edge k → ℤ) (p : Outer k) :
    boundary (graph k) x (.inl p) =
      x (.inl p) + x (.inr p) - x (.inl ((nextOuter k).symm p)) := by
  unfold boundary
  rw [Fintype.sum_sum_type]
  simp only [graph, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Sum.inl.injEq,
    reduceCtorEq, if_false, sub_zero, Finset.sum_sub_distrib]
  have heq (i : Outer k) : nextOuter k i = p ↔ i = (nextOuter k).symm p :=
    (nextOuter k).eq_symm_apply.symm
  simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem boundary_hub (x : Edge k → ℤ) (h : Hub) :
    boundary (graph k) x (.inr h) = - ∑ p : Outer k, if group p = h then x (.inr p) else 0 := by
  unfold boundary
  rw [Fintype.sum_sum_type]
  simp [graph, ← Finset.sum_neg_distrib]

theorem flow_outer_cycle (k : ℕ) : IsFlow (graph k) (indicator (outerEdges k)) := by
  intro v
  cases v with
  | inl p => rw [boundary_outer]; simp [indicator]
  | inr h => rw [boundary_hub]; simp [indicator]

def extendOuter (f : Outer k → ℤ) : Edge k → ℤ :=
  Sum.elim f (fun p => f ((nextOuter k).symm p) - f p)

theorem extendOuter_at_outer (f : Outer k → ℤ) (p : Outer k) :
    boundary (graph k) (extendOuter f) (.inl p) = 0 := by
  rw [boundary_outer]
  simp [extendOuter]

theorem extendOuter_spoke_total (f : Outer k → ℤ) :
    ∑ p : Outer k, extendOuter f (.inr p) = 0 := by
  simp only [extendOuter, Sum.elim_inr, Finset.sum_sub_distrib, Equiv.sum_comp, sub_self]

def lowerCell (k : ℕ) (i : Fin k) : Cell k := Fin.natAdd k i

def upperCell (k : ℕ) (i : Fin k) : Cell k := Fin.castAdd k i

theorem hub_even_balance (x : Edge k → ℤ)
    (hupper : (∑ p : Outer k, if group p = .upper then x (.inr p) else 0) = 0)
    (hlower : (∑ p : Outer k, if group p = .lower then x (.inr p) else 0) = 0)
    (htotal : (∑ p : Outer k, x (.inr p)) = 0) :
    (∑ p : Outer k, if group p = .even then x (.inr p) else 0) = 0 := by
  have h (p : Outer k) :
      (if group p = .even then x (.inr p) else 0) =
        x (.inr p) -
          (if group p = .upper then x (.inr p) else 0) -
          (if group p = .lower then x (.inr p) else 0) := by
    cases hh : group p <;> simp
  simp_rw [h, Finset.sum_sub_distrib, htotal, hupper, hlower, sub_self]

theorem sum_upper_hub (x : Edge k → ℤ) :
    (∑ p : Outer k, if group p = .upper then x (.inr p) else 0) =
      ∑ i : Fin k, x (.inr (upperCell k i, true)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, group]
  rw [Fin.sum_univ_add]
  simp [upperCell]

theorem sum_lower_hub (x : Edge k → ℤ) :
    (∑ p : Outer k, if group p = .lower then x (.inr p) else 0) =
      ∑ i : Fin k, x (.inr (lowerCell k i, true)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, group]
  rw [Fin.sum_univ_add]
  simp [lowerCell]

theorem extendOuter_flow (f : Outer k → ℤ)
    (hupper : (∑ i : Fin k, (f (upperCell k i, false) - f (upperCell k i, true))) = 0)
    (hlower : (∑ i : Fin k, (f (lowerCell k i, false) - f (lowerCell k i, true))) = 0) :
    IsFlow (graph k) (extendOuter f) := by
  have hu : (∑ p : Outer k, if group p = .upper then extendOuter f (.inr p) else 0) = 0 := by
    rw [sum_upper_hub]
    simpa [extendOuter, nextOuter] using hupper
  have hl : (∑ p : Outer k, if group p = .lower then extendOuter f (.inr p) else 0) = 0 := by
    rw [sum_lower_hub]
    simpa [extendOuter, nextOuter] using hlower
  intro v
  rcases v with p | h
  · exact extendOuter_at_outer f p
  · rw [boundary_hub]
    cases h with
    | upper => rw [hu, neg_zero]
    | lower => rw [hl, neg_zero]
    | even => rw [hub_even_balance _ hu hl (extendOuter_spoke_total f), neg_zero]


def initialOuter (p : Outer k) : ℤ :=
  if p.1.val < k then
    if p.2 then if p.1.val = 0 then -1 else (k : ℤ) - 1 else (k : ℤ) - 2
  else
    if p.2 then if p.1.val = k then 2 - (k : ℤ) else 2 else 1

def incrementFirst (p : Outer k) : ℤ := if p.1.val < k then 3 - (k : ℤ) else 0

def incrementSecond (p : Outer k) : ℤ := if p.1.val < k then 0 else 3

def intermediateOuter (p : Outer k) : ℤ := initialOuter p + incrementFirst p

def finalOuter (p : Outer k) : ℤ := intermediateOuter p + incrementSecond p

def firstFlow (k : ℕ) : Edge k → ℤ := extendOuter initialOuter

def middleFlow (k : ℕ) : Edge k → ℤ := extendOuter intermediateOuter

def lastFlow (k : ℕ) : Edge k → ℤ := extendOuter finalOuter

theorem initial_odd_upper (i : Fin k) :
    initialOuter (upperCell k i, false) - initialOuter (upperCell k i, true) =
      -1 + (if i.val = 0 then (k : ℤ) else 0) := by
  simp only [initialOuter, upperCell, Fin.val_castAdd, i.isLt, if_true,
    Bool.false_eq_true, if_false]
  split_ifs <;> omega

theorem initial_odd_lower (i : Fin k) :
    initialOuter (lowerCell k i, false) - initialOuter (lowerCell k i, true) =
      -1 + (if i.val = 0 then (k : ℤ) else 0) := by
  have h₁ : ¬k + i.val < k := by omega
  simp only [initialOuter, lowerCell, Fin.val_natAdd, h₁, if_false, if_true, Bool.false_eq_true]
  split_ifs <;> omega

theorem initial_odd_sum (hk : 0 < k) :
    (∑ i : Fin k, (-1 + if i.val = 0 then (k : ℤ) else 0)) = 0 := by
  have : NeZero k := ⟨by omega⟩
  simp [Finset.sum_add_distrib, Fin.val_eq_zero_iff]

theorem first_conserved (hk : 0 < k) : IsFlow (graph k) (firstFlow k) := by
  apply extendOuter_flow
  · simp_rw [initial_odd_upper]
    exact initial_odd_sum hk
  · simp_rw [initial_odd_lower]
    exact initial_odd_sum hk

theorem incrementFirst_conserved (k : ℕ) : IsFlow (graph k) (extendOuter incrementFirst) := by
  apply extendOuter_flow <;> simp [incrementFirst]

theorem incrementSecond_conserved (k : ℕ) : IsFlow (graph k) (extendOuter incrementSecond) := by
  apply extendOuter_flow <;> simp [incrementSecond]

theorem extendOuter_add (f g : Outer k → ℤ) (e : Edge k) :
    extendOuter (fun p => f p + g p) e = extendOuter f e + extendOuter g e := by
  cases e with
  | inl => rfl
  | inr => simp only [extendOuter, Sum.elim_inr]; ring

theorem middle_conserved (hk : 0 < k) : IsFlow (graph k) (middleFlow k) := by
  have h : middleFlow k = fun e => firstFlow k e + 1 * extendOuter incrementFirst e := by
    funext e
    change extendOuter (fun p => initialOuter p + incrementFirst p) e = _
    rw [extendOuter_add, one_mul]
    rfl
  rw [h]
  exact flow_add_scale (first_conserved hk) (incrementFirst_conserved k) 1

theorem last_conserved (hk : 0 < k) : IsFlow (graph k) (lastFlow k) := by
  have h : lastFlow k = fun e => middleFlow k e + 1 * extendOuter incrementSecond e := by
    funext e
    change extendOuter (fun p => intermediateOuter p + incrementSecond p) e = _
    rw [extendOuter_add, one_mul]
    rfl
  rw [h]
  exact flow_add_scale (middle_conserved hk) (incrementSecond_conserved k) 1

theorem boundary_odd_cut {x : Edge k → ℤ} (hx : IsFlow (graph k) x) (isUpper : Bool) :
    (∑ i : Fin k, (
      let cell := if isUpper then upperCell k i else lowerCell k i
      x (.inl (cell, true)) - x (.inl (cell, false)))) = 0 := by
  let hub := if isUpper then Hub.upper else Hub.lower
  let cell (i : Fin k) := if isUpper then upperCell k i else lowerCell k i
  have hHub := hx (.inr hub)
  rw [boundary_hub, neg_eq_zero] at hHub
  have hspoke : (∑ i : Fin k, x (.inr (cell i, true))) = 0 := by
    cases isUpper with
    | false => exact (sum_lower_hub x).symm.trans hHub
    | true => exact (sum_upper_hub x).symm.trans hHub
  have hlocal (i : Fin k) :
      x (.inl (cell i, true)) - x (.inl (cell i, false)) = - x (.inr (cell i, true)) := by
    have h := hx (.inl (cell i, true))
    rw [boundary_outer] at h
    change x (.inl (cell i, true)) + x (.inr (cell i, true)) - x (.inl (cell i, false)) = 0 at h
    omega
  change (∑ i : Fin k, (x (.inl (cell i, true)) - x (.inl (cell i, false)))) = 0
  simp_rw [hlocal, Finset.sum_neg_distrib, hspoke, neg_zero]

theorem initial_outer_range (hk : 6 ≤ k) (p : Outer k) :
    InRange (k : ℤ) (initialOuter p) := by
  unfold initialOuter
  rcases p with ⟨i, b⟩
  split_ifs <;> exact ⟨by omega, by omega, by omega⟩

theorem intermediate_outer_range (hk : 6 ≤ k) (p : Outer k) :
    InRange (k : ℤ) (intermediateOuter p) := by
  unfold intermediateOuter initialOuter incrementFirst
  rcases p with ⟨i, b⟩
  split_ifs <;> exact ⟨by omega, by omega, by omega⟩

theorem final_outer_range (hk : 6 ≤ k) (p : Outer k) :
    InRange (k : ℤ) (finalOuter p) := by
  unfold finalOuter intermediateOuter initialOuter incrementFirst incrementSecond
  rcases p with ⟨i, b⟩
  split_ifs <;> exact ⟨by omega, by omega, by omega⟩

theorem initial_spoke_odd_range (hk : 6 ≤ k) (i : Cell k) :
    InRange (k : ℤ) (firstFlow k (.inr (i, true))) := by
  change InRange (k : ℤ) (initialOuter (i, false) - initialOuter (i, true))
  simp only [initialOuter, if_false, if_true, Bool.false_eq_true]
  split_ifs <;> exact ⟨by omega, by omega, by omega⟩

theorem increment_spoke_odd (i : Cell k) :
    extendOuter incrementFirst (.inr (i, true)) = 0 ∧
    extendOuter incrementSecond (.inr (i, true)) = 0 := by
  change incrementFirst (i, false) - incrementFirst (i, true) = 0 ∧
    incrementSecond (i, false) - incrementSecond (i, true) = 0
  simp [incrementFirst, incrementSecond]

theorem predecessor_cases (hk : 0 < k) (i : Cell k) :
    ((finRotate (k + k)).symm i).val =
      if i.val = 0 then k + k - 1 else i.val - 1 := by
  have : NeZero (k + k) := ⟨by omega⟩
  by_cases h : i.val = 0
  · have hz : i = 0 := Fin.val_eq_zero_iff.mp h
    have hlast : finRotate (k + k) (⟨k + k - 1, by omega⟩ : Cell k) = i := by
      rw [hz, finRotate_apply]
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_zero]
      have hn : (1 : Cell k).val = 1 := by simp [Nat.mod_eq_of_lt (show 1 < k + k by omega)]
      rw [hn, Nat.sub_add_cancel (by omega), Nat.mod_self]
    rw [if_pos h, ← (finRotate (k + k)).eq_symm_apply.mpr hlast]
  · rw [if_neg h, coe_finRotate_symm_of_ne_zero (fun hz => h (congrArg Fin.val hz))]

theorem initial_spoke_even_range (hk : 6 ≤ k) (i : Cell k) :
    InRange (k : ℤ) (firstFlow k (.inr (i, false))) := by
  change InRange (k : ℤ) (initialOuter ((finRotate (k + k)).symm i, true) - initialOuter (i, false))
  simp only [initialOuter, if_true, if_false, Bool.false_eq_true,
    predecessor_cases (by omega : 0 < k)]
  split_ifs <;> exact ⟨by omega, by omega, by omega⟩

theorem intermediate_spoke_even_range (hk : 6 ≤ k) (i : Cell k) :
    InRange (k : ℤ) (middleFlow k (.inr (i, false))) := by
  change InRange (k : ℤ)
    (intermediateOuter ((finRotate (k + k)).symm i, true) - intermediateOuter (i, false))
  simp only [intermediateOuter, initialOuter, incrementFirst, if_true, if_false, Bool.false_eq_true,
    predecessor_cases (by omega : 0 < k)]
  split_ifs <;> exact ⟨by omega, by omega, by omega⟩

theorem final_spoke_even_range (hk : 6 ≤ k) (i : Cell k) :
    InRange (k : ℤ) (lastFlow k (.inr (i, false))) := by
  change InRange (k : ℤ) (finalOuter ((finRotate (k + k)).symm i, true) - finalOuter (i, false))
  simp only [finalOuter, intermediateOuter, initialOuter, incrementFirst, incrementSecond,
    if_true, if_false, Bool.false_eq_true, predecessor_cases (by omega : 0 < k)]
  split_ifs <;> exact ⟨by omega, by omega, by omega⟩

theorem first_isKFlow (hk : 6 ≤ k) : IsKFlow (graph k) (k : ℤ) (firstFlow k) := by
  refine ⟨first_conserved (by omega), ?_⟩
  rintro (p | ⟨i, b⟩)
  · exact initial_outer_range hk p
  · cases b
    · exact initial_spoke_even_range hk i
    · exact initial_spoke_odd_range hk i

theorem middle_isKFlow (hk : 6 ≤ k) : IsKFlow (graph k) (k : ℤ) (middleFlow k) := by
  refine ⟨middle_conserved (by omega), ?_⟩
  rintro (p | ⟨i, b⟩)
  · exact intermediate_outer_range hk p
  · cases b
    · exact intermediate_spoke_even_range hk i
    · have h := (increment_spoke_odd i).1
      change incrementFirst (i, false) - incrementFirst (i, true) = 0 at h
      have he : middleFlow k (.inr (i, true)) = firstFlow k (.inr (i, true)) := by
        change (initialOuter (i, false) + incrementFirst (i, false)) -
          (initialOuter (i, true) + incrementFirst (i, true)) =
          initialOuter (i, false) - initialOuter (i, true)
        omega
      rw [he]
      exact initial_spoke_odd_range hk i

theorem last_isKFlow (hk : 6 ≤ k) : IsKFlow (graph k) (k : ℤ) (lastFlow k) := by
  refine ⟨last_conserved (by omega), ?_⟩
  rintro (p | ⟨i, b⟩)
  · exact final_outer_range hk p
  · cases b
    · exact final_spoke_even_range hk i
    · have h := increment_spoke_odd i
      change (incrementFirst (i, false) - incrementFirst (i, true) = 0) ∧
        (incrementSecond (i, false) - incrementSecond (i, true) = 0) at h
      have he : lastFlow k (.inr (i, true)) = firstFlow k (.inr (i, true)) := by
        change (initialOuter (i, false) + incrementFirst (i, false) + incrementSecond (i, false)) -
          (initialOuter (i, true) + incrementFirst (i, true) + incrementSecond (i, true)) =
          initialOuter (i, false) - initialOuter (i, true)
        omega
      rw [he]
      exact initial_spoke_odd_range hk i

end ModularFlowLifting
