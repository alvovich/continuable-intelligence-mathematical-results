import ModularFlowLifting.Obstruction

open scoped BigOperators

namespace ModularFlowLifting

variable {k : ℕ}

/-- The two half-cycles, traversed in the direction of the outer cycle. -/
def halfCycle (upper : Bool) (e : Edge k) : ℤ :=
  match e with
  | .inl p => if (p.1.val < k) = (upper = true) then 1 else 0
  | .inr p =>
    if p.2 then 0
    else if p.1.val = 0 then (if upper then -1 else 1)
    else if p.1.val = k then (if upper then 1 else -1)
    else 0

theorem incrementFirst_eq_cycle (hk : 6 ≤ k) (e : Edge k) :
    extendOuter incrementFirst e = (3 - (k : ℤ)) * halfCycle true e := by
  rcases e with ⟨i, b⟩ | ⟨i, b⟩
  · change incrementFirst (i, b) = _
    simp [incrementFirst, halfCycle]
  · cases b with
    | true =>
      change incrementFirst (i, false) - incrementFirst (i, true) =
        (3 - (k : ℤ)) * halfCycle true (.inr (i, true))
      simp [incrementFirst, halfCycle]
    | false =>
      change incrementFirst ((finRotate (k + k)).symm i, true) - incrementFirst (i, false) =
        (3 - (k : ℤ)) * halfCycle true (.inr (i, false))
      simp only [incrementFirst, halfCycle, Bool.false_eq_true, if_false, if_true,
        predecessor_cases (by omega : 0 < k)]
      split_ifs <;> omega

theorem incrementSecond_eq_cycle (hk : 6 ≤ k) (e : Edge k) :
    extendOuter incrementSecond e = 3 * halfCycle false e := by
  rcases e with ⟨i, b⟩ | ⟨i, b⟩
  · change incrementSecond (i, b) = _
    by_cases h : i.val < k <;> simp [incrementSecond, halfCycle, h]
  · cases b with
    | true =>
      change incrementSecond (i, false) - incrementSecond (i, true) =
        3 * halfCycle false (.inr (i, true))
      simp [incrementSecond, halfCycle]
    | false =>
      change incrementSecond ((finRotate (k + k)).symm i, true) - incrementSecond (i, false) =
        3 * halfCycle false (.inr (i, false))
      simp only [incrementSecond, halfCycle, Bool.false_eq_true, if_false,
        predecessor_cases (by omega : 0 < k)]
      split_ifs <;> omega

theorem bypass_step_one (hk : 6 ≤ k) (e : Edge k) :
    middleFlow k e = firstFlow k e + (3 - (k : ℤ)) * halfCycle true e := by
  change extendOuter (fun p => initialOuter p + incrementFirst p) e = _
  rw [extendOuter_add, incrementFirst_eq_cycle hk]
  rfl

theorem bypass_step_two (hk : 6 ≤ k) (e : Edge k) :
    lastFlow k e = middleFlow k e + 3 * halfCycle false e := by
  change extendOuter (fun p => intermediateOuter p + incrementSecond p) e = _
  rw [extendOuter_add, incrementSecond_eq_cycle hk]
  rfl

theorem halfCycle_sum (e : Edge k) :
    halfCycle true e + halfCycle false e = indicator (outerEdges k) e := by
  rcases e with ⟨i, b⟩ | ⟨i, b⟩
  · by_cases h : i.val < k <;> simp [halfCycle, indicator, h]
  · simp only [halfCycle, indicator, not_mem_outerEdges_inr, if_false, if_true,
      Bool.false_eq_true]
    split_ifs <;> norm_num

theorem last_lift (hk : 6 ≤ k) : Lift (graph k) (k : ℤ) (target k) (lastFlow k) := by
  refine ⟨last_isKFlow hk, fun e => ?_⟩
  have he : lastFlow k e =
      firstFlow k e + 3 * indicator (outerEdges k) e - (k : ℤ) * halfCycle true e := by
    rw [bypass_step_two hk e, bypass_step_one hk e, ← halfCycle_sum]
    ring
  have hmod : lastFlow k e ≡ firstFlow k e + 3 * indicator (outerEdges k) e [ZMOD (k : ℤ)] := by
    rw [modEq_dvd_sub, he]
    exact ⟨-halfCycle true e, by ring⟩
  exact (hmod.trans ((first_lift hk).2 e |>.add (Int.ModEq.refl _))).trans
    (shifted_congr (outerEdges k) (residues k) e).symm

theorem target_modular (hk : 6 ≤ k) : IsModularFlow (graph k) (k : ℤ) (target k) :=
  modFlow_of_lift (canonical_target hk) (last_lift hk)

theorem residues_ne_target (hk : 6 ≤ k) : residues k ≠ target k := by
  intro h
  let p : Outer k := (⟨0, by omega⟩, false)
  have hp : p.1.val < k := by dsimp [p]; omega
  have hr := outer_residue_values hk p
  change residues k (.inl p) = if p.1.val < k then (if false then (k : ℤ) - 1 else (k : ℤ) - 2)
    else (if false then 2 else 1) at hr
  simp only [hp, if_true, Bool.false_eq_true, if_false] at hr
  have heq : residues k (.inl p) = target k (.inl p) :=
    congrFun h (Sum.inl p)
  simp only [target, shiftedResidues, mem_outerEdges_inl, if_true, hr] at heq
  have hlt : (k : ℤ) < (k : ℤ) - 2 + 3 := by omega
  rw [if_pos hlt] at heq
  omega

theorem vertex_count (k : ℕ) : Fintype.card (Vertex k) = 4 * k + 3 := by
  have h : Fintype.card Hub = 3 := rfl
  simp [h]
  omega

theorem graph_loopless (e : Edge k) : (graph k).tail e ≠ (graph k).head e := by
  rcases e with ⟨i, b⟩ | p
  · cases b <;> simp [graph, nextOuter]
  · simp [graph]

theorem graph_no_parallel (hk : 6 ≤ k) (e f : Edge k)
    (h : ((graph k).tail e = (graph k).tail f ∧ (graph k).head e = (graph k).head f) ∨
      ((graph k).tail e = (graph k).head f ∧ (graph k).head e = (graph k).tail f)) : e = f := by
  rcases e with p | p <;> rcases f with q | q
  · rcases h with h | h
    · exact congrArg Sum.inl (Sum.inl.inj h.1)
    · have h₁ : p = nextOuter k q := Sum.inl.inj h.1
      have h₂ : nextOuter k p = q := Sum.inl.inj h.2
      have heq : nextOuter k (nextOuter k p) = p := by rw [h₂]; exact h₁.symm
      exfalso
      obtain ⟨i, b⟩ := p
      have hh : finRotate (k + k) i = i := by
        cases b with
        | false =>
          exact congrArg Prod.fst heq
        | true =>
          exact congrArg Prod.fst heq
      have : NeZero (k + k) := ⟨by omega⟩
      rw [finRotate_apply, add_eq_left] at hh
      have hnontrivial : (1 : Cell k).val = 1 := by
        simp [Nat.mod_eq_of_lt (show 1 < k + k by omega)]
      have hz := congrArg Fin.val hh
      rw [hnontrivial, Fin.val_zero] at hz
      omega
  · rcases h with h | h
    · exact (show False by simpa [graph] using h.2).elim
    · exact (show False by simpa [graph] using h.1).elim
  · rcases h with h | h
    · exact (show False by simpa [graph] using h.2).elim
    · exact (show False by simpa [graph] using h.2).elim
  · rcases h with h | h
    · exact congrArg Sum.inr (Sum.inl.inj h.1)
    · exact (show False by simpa [graph] using h.1).elim

end ModularFlowLifting
