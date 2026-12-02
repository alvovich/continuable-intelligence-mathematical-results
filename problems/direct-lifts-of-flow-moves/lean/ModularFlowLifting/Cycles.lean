import ModularFlowLifting.Bypass

namespace ModularFlowLifting

open Function

/-- A signed traversal of a simple cycle in the fixed reference orientation. -/
structure SimpleCycle {V E : Type*} (G : OrientedGraph V E) (χ : E → ℤ) where
  length : ℕ
  length_ge : 3 ≤ length
  vertex : Fin length → V
  edge : Fin length → E
  vertex_injective : Injective vertex
  edge_injective : Injective edge
  traversal : ∀ j,
    let e := edge j
    let u := vertex j
    let v := vertex (finRotate length j)
    (χ e = 1 ∧ G.tail e = u ∧ G.head e = v) ∨
    (χ e = -1 ∧ G.head e = u ∧ G.tail e = v)
  support : ∀ e, χ e ≠ 0 → ∃ j, edge j = e

variable {k : ℕ}

def outerLabel (p : Outer k) : ℕ := 2 * p.1.val + if p.2 then 1 else 0

theorem outerLabel_lt (p : Outer k) : outerLabel p < 4 * k := by
  obtain ⟨i, b⟩ := p
  have hi := i.isLt
  cases b <;> simp [outerLabel] <;> omega

def atOuter (i : Fin (4 * k)) : Outer k :=
  (⟨i.val / 2, by have := i.isLt; omega⟩, i.val % 2 == 1)

theorem label_atOuter (i : Fin (4 * k)) : outerLabel (atOuter i) = i.val := by
  unfold outerLabel atOuter
  dsimp only
  simp only [beq_iff_eq]
  split_ifs <;> omega

theorem atOuter_label (p : Outer k) : atOuter ⟨outerLabel p, outerLabel_lt p⟩ = p := by
  obtain ⟨i, b⟩ := p
  cases b <;> apply Prod.ext
  · apply Fin.ext; simp only [atOuter, outerLabel, Bool.false_eq_true, if_false, add_zero]; omega
  · simp [atOuter, outerLabel]
  · apply Fin.ext; simp only [atOuter, outerLabel, if_true]; omega
  · simp [atOuter, outerLabel]

theorem atOuter_injective (k : ℕ) : Injective (@atOuter k) := by
  intro i j h
  exact Fin.ext (by simpa only [label_atOuter] using congrArg outerLabel h)

theorem val_rotate {n : ℕ} (hn : 1 < n) (j : Fin n) :
    (finRotate n j).val = (j.val + 1) % n := by
  have : NeZero n := ⟨by omega⟩
  rw [finRotate_apply, Fin.val_add]
  simp [Nat.mod_eq_of_lt hn]

theorem nextOuter_label (hk : 0 < k) (p : Outer k) :
    outerLabel (nextOuter k p) = (outerLabel p + 1) % (4 * k) := by
  obtain ⟨i, b⟩ := p
  have hi := i.isLt
  cases b with
  | false =>
    change 2 * i.val + 1 = (2 * i.val + 0 + 1) % (4 * k)
    rw [Nat.mod_eq_of_lt (by omega)]
  | true =>
    change 2 * (finRotate (k + k) i).val + 0 = (2 * i.val + 1 + 1) % (4 * k)
    rw [val_rotate (by omega)]
    by_cases h : i.val + 1 < k + k
    · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show 2 * i.val + 1 + 1 < 4 * k by omega)]
      omega
    · have heq : i.val + 1 = k + k := by omega
      rw [heq, Nat.mod_self, show 2 * i.val + 1 + 1 = 4 * k by omega, Nat.mod_self]

theorem next_atOuter (hk : 0 < k) (i : Fin (4 * k)) :
    nextOuter k (atOuter i) = atOuter (finRotate (4 * k) i) := by
  have h₁ := nextOuter_label hk (atOuter i)
  rw [label_atOuter] at h₁
  have h₂ : (⟨outerLabel (nextOuter k (atOuter i)), outerLabel_lt _⟩ : Fin (4 * k)) =
      finRotate (4 * k) i :=
    Fin.ext (h₁.trans (val_rotate (by omega) i).symm)
  rw [← h₂, atOuter_label]

def outerTour (hk : 6 ≤ k) : SimpleCycle (graph k) (indicator (outerEdges k)) where
  length := 4 * k
  length_ge := by omega
  vertex j := .inl (atOuter j)
  edge j := .inl (atOuter j)
  vertex_injective := fun _ _ h => atOuter_injective k (Sum.inl.inj h)
  edge_injective := fun _ _ h => atOuter_injective k (Sum.inl.inj h)
  traversal j := Or.inl ⟨by simp [indicator], rfl, by
    change Sum.inl (nextOuter k (atOuter j)) = Sum.inl (atOuter (finRotate (4 * k) j))
    rw [next_atOuter (by omega)]⟩
  support := by
    rintro (p | p) h
    · exact ⟨⟨outerLabel p, outerLabel_lt p⟩, congrArg Sum.inl (atOuter_label p)⟩
    · exact (h (by simp [indicator])).elim

def halfOffset (upper : Bool) (k : ℕ) : ℕ := if upper then 0 else 2 * k

def halfAt (hk : 6 ≤ k) (upper : Bool) (j : ℕ) : Outer k :=
  atOuter ⟨(halfOffset upper k + j) % (4 * k), Nat.mod_lt _ (by omega)⟩

theorem label_halfAt (hk : 6 ≤ k) (upper : Bool) (j : ℕ) :
    outerLabel (halfAt hk upper j) = (halfOffset upper k + j) % (4 * k) :=
  label_atOuter _

theorem next_halfAt (hk : 6 ≤ k) (upper : Bool) (j : ℕ) :
    nextOuter k (halfAt hk upper j) = halfAt hk upper (j + 1) := by
  unfold halfAt
  rw [next_atOuter (by omega)]
  congr 1
  apply Fin.ext
  rw [val_rotate (by omega)]
  change ((halfOffset upper k + j) % (4 * k) + 1) % (4 * k) =
    (halfOffset upper k + (j + 1)) % (4 * k)
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem halfAt_inj (hk : 6 ≤ k) (upper : Bool) {i j : ℕ} (hi : i ≤ 2 * k) (hj : j ≤ 2 * k)
    (h : halfAt hk upper i = halfAt hk upper j) : i = j := by
  have heq := congrArg outerLabel h
  simp only [label_halfAt] at heq
  cases upper with
  | true =>
    simp only [halfOffset, if_true, zero_add] at heq
    rw [Nat.mod_eq_of_lt (show i < 4 * k by omega),
      Nat.mod_eq_of_lt (show j < 4 * k by omega)] at heq
    exact heq
  | false =>
    simp only [halfOffset, Bool.false_eq_true, if_false] at heq
    by_cases hi' : i = 2 * k <;> by_cases hj' : j = 2 * k
    · omega
    · rw [hi', show 2 * k + 2 * k = 4 * k by omega, Nat.mod_self,
        Nat.mod_eq_of_lt (show 2 * k + j < 4 * k by omega)] at heq
      omega
    · rw [hj', show 2 * k + 2 * k = 4 * k by omega, Nat.mod_self,
        Nat.mod_eq_of_lt (show 2 * k + i < 4 * k by omega)] at heq
      omega
    · rw [Nat.mod_eq_of_lt (show 2 * k + i < 4 * k by omega),
        Nat.mod_eq_of_lt (show 2 * k + j < 4 * k by omega)] at heq
      omega

theorem halfAt_outer_sign (hk : 6 ≤ k) (upper : Bool) {j : ℕ} (hj : j < 2 * k) :
    halfCycle upper (.inl (halfAt hk upper j)) = 1 := by
  cases upper with
  | true =>
    have h : (halfAt hk true j).1.val < k := by
      unfold halfAt atOuter halfOffset
      simp only [if_true, zero_add]
      rw [Nat.mod_eq_of_lt (show j < 4 * k by omega)]
      omega
    simp [halfCycle, h]
  | false =>
    have h : ¬(halfAt hk false j).1.val < k := by
      unfold halfAt atOuter halfOffset
      simp only [Bool.false_eq_true, if_false]
      rw [Nat.mod_eq_of_lt (show 2 * k + j < 4 * k by omega)]
      omega
    simp [halfCycle, h]

def evenOuter (i : Cell k) : Outer k := (i, false)

theorem halfAt_start (hk : 6 ≤ k) (upper : Bool) :
    halfAt hk upper 0 = evenOuter ⟨halfOffset upper k / 2, by
      cases upper <;> simp [halfOffset] <;> omega⟩ := by
  unfold halfAt atOuter evenOuter
  have h : halfOffset upper k < 4 * k := by cases upper <;> simp [halfOffset] <;> omega
  simp only [Nat.add_zero, Nat.mod_eq_of_lt h]
  apply Prod.ext
  · rfl
  · cases upper <;> simp [halfOffset]

theorem halfAt_end (hk : 6 ≤ k) (upper : Bool) :
    halfAt hk upper (2 * k) = halfAt hk (!upper) 0 := by
  unfold halfAt
  congr 1
  apply Fin.ext
  cases upper <;> simp [halfOffset, show 2 * k + 2 * k = 4 * k by omega]

theorem halfAt_group (hk : 6 ≤ k) (upper : Bool) :
    group (halfAt hk upper 0) = .even := by rw [halfAt_start]; simp [evenOuter, group]

theorem halfAt_spoke_sign (hk : 6 ≤ k) (upper : Bool) :
    halfCycle upper (.inr (halfAt hk upper 0)) = -1 ∧
    halfCycle upper (.inr (halfAt hk upper (2 * k))) = 1 := by
  rw [halfAt_end, halfAt_start, halfAt_start]
  have hk' : k ≠ 0 := by omega
  cases upper <;> simp [halfCycle, evenOuter, halfOffset, hk']

def halfVertex (hk : 6 ≤ k) (upper : Bool) (j : Fin (2 * k + 2)) : Vertex k :=
  if j.val ≤ 2 * k then .inl (halfAt hk upper j.val) else .inr .even

def halfEdge (hk : 6 ≤ k) (upper : Bool) (j : Fin (2 * k + 2)) : Edge k :=
  if j.val < 2 * k then .inl (halfAt hk upper j.val)
  else if j.val = 2 * k then .inr (halfAt hk upper (2 * k)) else .inr (halfAt hk upper 0)

theorem halfVertex_injective (hk : 6 ≤ k) (upper : Bool) : Injective (halfVertex hk upper) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  unfold halfVertex at h
  split_ifs at h with h₁ h₂ h₂ <;> try contradiction
  · exact halfAt_inj hk upper h₁ h₂ (Sum.inl.inj h)
  · omega

theorem halfEdge_injective (hk : 6 ≤ k) (upper : Bool) : Injective (halfEdge hk upper) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  have hse : halfAt hk upper (2 * k) ≠ halfAt hk upper 0 := by
    intro h'
    have := halfAt_inj hk upper (show 2 * k ≤ 2 * k from le_rfl)
      (show 0 ≤ 2 * k from Nat.zero_le _) h'
    omega
  apply Fin.ext
  unfold halfEdge at h
  split_ifs at h
  · exact halfAt_inj hk upper (by omega) (by omega) (Sum.inl.inj h)
  · omega
  · exact (hse (Sum.inr.inj h)).elim
  · exact (hse (Sum.inr.inj h).symm).elim
  · omega

theorem half_traversal (hk : 6 ≤ k) (upper : Bool) (j : Fin (2 * k + 2)) :
    let e := halfEdge hk upper j
    let u := halfVertex hk upper j
    let v := halfVertex hk upper (finRotate (2 * k + 2) j)
    (halfCycle upper e = 1 ∧ (graph k).tail e = u ∧ (graph k).head e = v) ∨
    (halfCycle upper e = -1 ∧ (graph k).head e = u ∧ (graph k).tail e = v) := by
  dsimp only
  have hj := j.isLt
  have hrot := val_rotate (show 1 < 2 * k + 2 by omega) j
  rcases lt_trichotomy j.val (2 * k) with h | h | h
  · have hnext : (finRotate (2 * k + 2) j).val = j.val + 1 := by
      rw [hrot, Nat.mod_eq_of_lt (by omega)]
    simp only [halfEdge, if_pos h, halfVertex, if_pos h.le, hnext,
      if_pos (show j.val + 1 ≤ 2 * k by omega)]
    exact Or.inl ⟨halfAt_outer_sign hk upper h, rfl, congrArg Sum.inl (next_halfAt hk upper _)⟩
  · have hnext : (finRotate (2 * k + 2) j).val = 2 * k + 1 := by
      rw [hrot, h, Nat.mod_eq_of_lt (by omega)]
    simp only [halfEdge, h, lt_self_iff_false, if_false, if_true, halfVertex, le_refl,
      hnext, Nat.not_succ_le_self]
    exact Or.inl ⟨(halfAt_spoke_sign hk upper).2, rfl, by
      change Sum.inr (group (halfAt hk upper (2 * k))) = Sum.inr Hub.even
      rw [halfAt_end, halfAt_group]⟩
  · have hnext : (finRotate (2 * k + 2) j).val = 0 := by
      rw [hrot, show j.val + 1 = 2 * k + 2 by omega, Nat.mod_self]
    have hn₁ : ¬j.val < 2 * k := by omega
    have hn₂ : j.val ≠ 2 * k := by omega
    have hn₃ : ¬j.val ≤ 2 * k := by omega
    simp only [halfEdge, if_neg hn₁, if_neg hn₂, halfVertex, if_neg hn₃, hnext, zero_le, if_true]
    exact Or.inr ⟨(halfAt_spoke_sign hk upper).1, by
      change Sum.inr (group (halfAt hk upper 0)) = Sum.inr Hub.even
      rw [halfAt_group], rfl⟩

theorem half_support (hk : 6 ≤ k) (upper : Bool) (e : Edge k)
    (he : halfCycle upper e ≠ 0) : ∃ j, halfEdge hk upper j = e := by
  rcases e with p | ⟨i, b⟩
  · have hsign : (p.1.val < k) = (upper = true) := by
      by_contra! hn
      exact he (by simp [halfCycle, hn])
    let j := outerLabel p - halfOffset upper k
    have hsum : halfOffset upper k + j = outerLabel p := by
      cases upper with
      | true => simp [j, halfOffset]
      | false =>
        have h : k ≤ p.1.val := by simpa using hsign
        unfold j halfOffset outerLabel
        simp only [Bool.false_eq_true, if_false]
        split_ifs <;> omega
    have hj : j < 2 * k := by
      have hp := p.1.isLt
      cases upper with
      | true =>
        have h : p.1.val < k := by simpa using hsign
        unfold j halfOffset outerLabel
        simp only [if_true, Nat.sub_zero]
        split_ifs <;> omega
      | false =>
        unfold j halfOffset outerLabel
        simp only [Bool.false_eq_true, if_false]
        split_ifs <;> omega
    have hat : halfAt hk upper j = p := by
      unfold halfAt
      rw [← atOuter_label p]
      congr 1
      apply Fin.ext
      change (halfOffset upper k + j) % (4 * k) = outerLabel p
      rw [hsum, Nat.mod_eq_of_lt (outerLabel_lt p)]
    exact ⟨⟨j, by omega⟩, by simp only [halfEdge, if_pos hj, hat]⟩
  · cases b with
    | true => exact (he (by simp [halfCycle])).elim
    | false =>
      have hcases : i.val = 0 ∨ i.val = k := by
        by_contra! hn
        exact he (by simp [halfCycle, hn.1, hn.2])
      have hc : (i, false) = halfAt hk upper 0 ∨ (i, false) = halfAt hk upper (2 * k) := by
        rw [halfAt_end, halfAt_start, halfAt_start]
        cases upper with
        | true =>
          rcases hcases with h | h
          · left; exact Prod.ext (Fin.ext (by simpa [halfOffset, evenOuter] using h)) rfl
          · right; exact Prod.ext (Fin.ext (by simpa [halfOffset, evenOuter] using h)) rfl
        | false =>
          rcases hcases with h | h
          · right; exact Prod.ext (Fin.ext (by simpa [halfOffset, evenOuter] using h)) rfl
          · left; exact Prod.ext (Fin.ext (by simpa [halfOffset, evenOuter] using h)) rfl
      rcases hc with h | h
      · refine ⟨⟨2 * k + 1, by omega⟩, ?_⟩
        simp only [halfEdge, Nat.not_succ_lt_self, if_false, Nat.succ_ne_self]
        rw [← h]
      · refine ⟨⟨2 * k, by omega⟩, ?_⟩
        simp only [halfEdge, lt_self_iff_false, if_false, if_true]
        rw [← h]

def halfTour (hk : 6 ≤ k) (upper : Bool) : SimpleCycle (graph k) (halfCycle upper) where
  length := 2 * k + 2
  length_ge := by omega
  vertex := halfVertex hk upper
  edge := halfEdge hk upper
  vertex_injective := halfVertex_injective hk upper
  edge_injective := halfEdge_injective hk upper
  traversal := half_traversal hk upper
  support := half_support hk upper

def AdjacentByCycle {V E : Type*} (G : OrientedGraph V E) (x y : E → ℤ) : Prop :=
  ∃ (χ : E → ℤ) (t : ℤ), Nonempty (SimpleCycle G χ) ∧ t ≠ 0 ∧
    ∀ e, y e = x e + t * χ e

theorem obstruction_and_bypass (hk : 6 ≤ k) :
    IsModularFlow (graph k) (k : ℤ) (residues k) ∧
    IsModularFlow (graph k) (k : ℤ) (target k) ∧ residues k ≠ target k ∧
    Nonempty (SimpleCycle (graph k) (indicator (outerEdges k))) ∧
    ¬ DirectLift (graph k) (k : ℤ) 3 (outerEdges k) (residues k) ∧
    Lift (graph k) (k : ℤ) (residues k) (firstFlow k) ∧
    IsKFlow (graph k) (k : ℤ) (middleFlow k) ∧
    Lift (graph k) (k : ℤ) (target k) (lastFlow k) ∧
    AdjacentByCycle (graph k) (firstFlow k) (middleFlow k) ∧
    AdjacentByCycle (graph k) (middleFlow k) (lastFlow k) :=
  ⟨initial_modular hk, target_modular hk, residues_ne_target hk, ⟨outerTour hk⟩,
    no_direct_lift hk, first_lift hk, middle_isKFlow hk, last_lift hk,
    ⟨halfCycle true, 3 - (k : ℤ), ⟨halfTour hk true⟩, by omega, bypass_step_one hk⟩,
    ⟨halfCycle false, 3, ⟨halfTour hk false⟩, by norm_num, bypass_step_two hk⟩⟩

theorem SimpleCycle.signs {V E : Type*} {G : OrientedGraph V E} {χ : E → ℤ}
    (C : SimpleCycle G χ) (e : E) : χ e = 0 ∨ χ e = 1 ∨ χ e = -1 := by
  by_cases he : χ e = 0
  · exact Or.inl he
  · obtain ⟨j, hj⟩ := C.support e he
    have hs := C.traversal j
    dsimp only at hs
    rw [hj] at hs
    exact Or.inr (hs.imp And.left And.left)

theorem constant_outer_difference (hk : 6 ≤ k) {x x' : Edge k → ℤ}
    (hx : IsFlow (graph k) x) (hx' : IsFlow (graph k) x')
    (hsp : ∀ p, x' (.inr p) = x (.inr p)) :
    ∃ t : ℤ, ∀ e, x' e = x e + t * indicator (outerEdges k) e := by
  let origin : Fin (4 * k) := ⟨0, by omega⟩
  let t : ℤ := x' (.inl (atOuter origin)) - x (.inl (atOuter origin))
  have hlocal (p : Outer k) :
      x' (.inl (nextOuter k p)) - x (.inl (nextOuter k p)) = x' (.inl p) - x (.inl p) := by
    have h₁ := hx (.inl (nextOuter k p))
    have h₂ := hx' (.inl (nextOuter k p))
    rw [boundary_outer, Equiv.symm_apply_apply] at h₁ h₂
    rw [hsp] at h₂
    omega
  have hconstant (j : ℕ) (hj : j < 4 * k) :
      x' (.inl (atOuter ⟨j, hj⟩)) - x (.inl (atOuter ⟨j, hj⟩)) = t := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : j < 4 * k := by omega
      have hrotate : finRotate (4 * k) (⟨j, hj'⟩ : Fin (4 * k)) = ⟨j + 1, hj⟩ := by
        apply Fin.ext
        rw [val_rotate (by omega)]
        change (j + 1) % (4 * k) = j + 1
        exact Nat.mod_eq_of_lt hj
      have hp := hlocal (atOuter ⟨j, hj'⟩)
      rw [next_atOuter (by omega), hrotate] at hp
      exact hp.trans (ih hj')
  refine ⟨t, fun e => ?_⟩
  rcases e with p | p
  · have h := hconstant (outerLabel p) (outerLabel_lt p)
    rw [atOuter_label] at h
    simp only [indicator, mem_outerEdges_inl, if_true, mul_one]
    omega
  · simpa only [indicator, not_mem_outerEdges_inr, if_false, mul_zero, add_zero] using hsp p

theorem lift_modular_step {V E : Type*} [Fintype E] [DecidableEq V]
    {G : OrientedGraph V E} {m : ℤ} {r s x y : E → ℤ} {χ : E → ℤ} {t : ℤ}
    (hx : Lift G m r x) (hy : Lift G m s y) (h : ∀ e, y e = x e + t * χ e) (e : E) :
    s e ≡ r e + t * χ e [ZMOD m] := by
  exact (hy.2 e).symm.trans ((h e).symm ▸ (hx.2 e).add (Int.ModEq.refl _))

theorem no_adjacent_lifts (hk : 6 ≤ k) {x y : Edge k → ℤ}
    (hx : Lift (graph k) (k : ℤ) (residues k) x)
    (hy : Lift (graph k) (k : ℤ) (target k) y) :
    ¬ AdjacentByCycle (graph k) x y := by
  rintro ⟨χ, t, ⟨C⟩, _, h⟩
  have ht : ¬ (k : ℤ) ∣ t := by
    intro ht
    have htmod : t ≡ 0 [ZMOD (k : ℤ)] := modEq_dvd_sub.mpr (by simpa only [sub_zero] using ht)
    apply residues_ne_target hk
    funext e
    have hmod := lift_modular_step hx hy h e
    have hzero : residues k e + t * χ e ≡ residues k e [ZMOD (k : ℤ)] := by
      simpa only [zero_mul, add_zero] using (Int.ModEq.refl (residues k e)).add
        (htmod.mul (Int.ModEq.refl (χ e)))
    have hr := canonical_residues hk e
    have hs := canonical_target hk e
    have hbounded : InRange (k : ℤ) (target k e) := ⟨by omega, hs.2, by omega⟩
    rcases bounded_representatives hr.1 hr.2 hbounded (hmod.trans hzero) with hh | hh
    · exact hh.symm
    · omega
  have hspoke (p : Outer k) : y (.inr p) = x (.inr p) := by
    let e : Edge k := .inr p
    have htarget : target k e = residues k e := by
      simp [target, e, shiftedResidues]
    have hmod := lift_modular_step hx hy h e
    rw [htarget, modEq_dvd_sub] at hmod
    have hdiv : (k : ℤ) ∣ t * χ e := by
      simpa only [sub_add_cancel_left, dvd_neg] using hmod
    have hzero : χ e = 0 := by
      rcases C.signs e with hs | hs | hs
      · exact hs
      · exact (ht (by simpa only [hs, mul_one] using hdiv)).elim
      · exact (ht (by simpa only [hs, mul_neg_one, dvd_neg] using hdiv)).elim
    simpa only [hzero, mul_zero, add_zero, e] using h e
  obtain ⟨u, hu⟩ := constant_outer_difference hk hx.1.1 hy.1.1 hspoke
  have hnu : u ≠ 0 := by
    intro hzero
    apply residues_ne_target hk
    funext e
    have hx' := hx.2 e
    have hy' := hy.2 e
    rw [hu e, hzero, zero_mul, add_zero] at hy'
    have hr := canonical_residues hk e
    have hs := canonical_target hk e
    have hb : InRange (k : ℤ) (residues k e) := ⟨by omega, hr.2, by omega⟩
    rcases bounded_representatives hs.1 hs.2 hb (hx'.symm.trans hy') with hh | hh
    · exact hh
    · omega
  exact no_direct_lift hk ⟨x, y, u, hnu, hx, hy, hu⟩

end ModularFlowLifting
