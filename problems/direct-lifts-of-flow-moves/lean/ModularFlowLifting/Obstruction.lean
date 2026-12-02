import ModularFlowLifting.Witness

open scoped BigOperators

namespace ModularFlowLifting

variable {k : ℕ}

def canonicalValue (k : ℤ) (x : ℤ) : ℤ := if x < 0 then x + k else x

theorem canonicalValue_range {k x : ℤ} (hx : InRange k x) :
    1 ≤ canonicalValue k x ∧ canonicalValue k x ≤ k - 1 := by
  unfold canonicalValue
  split_ifs <;> obtain ⟨_, _, _⟩ := hx <;> omega

theorem canonicalValue_congr (k x : ℤ) :
    x ≡ canonicalValue k x [ZMOD k] := by
  rw [modEq_dvd_sub]
  unfold canonicalValue
  split_ifs
  · exact ⟨-1, by ring⟩
  · exact ⟨0, by ring⟩

def residues (k : ℕ) (e : Edge k) : ℤ := canonicalValue (k : ℤ) (firstFlow k e)

def target (k : ℕ) : Edge k → ℤ := shiftedResidues (k : ℤ) 3 (outerEdges k) (residues k)

theorem first_lift (hk : 6 ≤ k) : Lift (graph k) (k : ℤ) (residues k) (firstFlow k) :=
  ⟨first_isKFlow hk, fun _ => canonicalValue_congr _ _⟩

theorem canonical_residues (hk : 6 ≤ k) : Canonical (k : ℤ) (residues k) :=
  fun e => canonicalValue_range ((first_isKFlow hk).2 e)

theorem outer_residue_values (hk : 6 ≤ k) (p : Outer k) :
    residues k (.inl p) =
      if p.1.val < k then
        if p.2 then (k : ℤ) - 1 else (k : ℤ) - 2
      else
        if p.2 then 2 else 1 := by
  change canonicalValue (k : ℤ) (initialOuter p) = _
  rcases p with ⟨i, b⟩
  simp only [canonicalValue, initialOuter]
  split_ifs <;> omega

theorem shift_no_zero (hk : 6 ≤ k) (e : Edge k) (he : e ∈ outerEdges k) :
    residues k e + 3 ≠ (k : ℤ) := by
  rcases e with p | p
  · rw [outer_residue_values hk]
    split_ifs <;> omega
  · exact (not_mem_outerEdges_inr p he).elim

theorem canonical_target (hk : 6 ≤ k) : Canonical (k : ℤ) (target k) :=
  shifted_canonical (canonical_residues hk) ⟨by omega, by omega⟩ (shift_no_zero hk)

theorem modFlow_of_lift {V E : Type*} [Fintype E] [DecidableEq V]
    {G : OrientedGraph V E} {m : ℤ} {r x : E → ℤ} (hr : Canonical m r)
    (hx : Lift G m r x) : IsModularFlow G m r := by
  obtain ⟨y, hy, _⟩ := selector_from_lift hr hx
  exact ⟨hr, fun v => ⟨boundary G y v, hy.2 v⟩⟩

theorem initial_modular (hk : 6 ≤ k) : IsModularFlow (graph k) (k : ℤ) (residues k) :=
  modFlow_of_lift (canonical_residues hk) (first_lift hk)

theorem no_upper_test (hk : 6 ≤ k) :
    ¬ UpperTest (graph k) (k : ℤ) 3 (outerEdges k) (residues k) := by
  rintro ⟨y, hy, htest⟩
  let x : Edge k → ℤ := fun e => residues k e - (k : ℤ) * y e
  have hx : Lift (graph k) (k : ℤ) (residues k) x := lift_from_selector (canonical_residues hk) hy
  have hsum := boundary_odd_cut hx.1.1 true
  have hterm (i : Fin k) :
      x (.inl (upperCell k i, true)) - x (.inl (upperCell k i, false)) = 1 := by
    have ho := outer_residue_values hk (upperCell k i, true)
    have he := outer_residue_values hk (upperCell k i, false)
    have hi : (upperCell k i).val < k := i.isLt
    simp only [hi, if_true, Bool.false_eq_true, if_false] at ho he
    have hy₁ := htest (.inl (upperCell k i, true)) (mem_outerEdges_inl _) (by omega)
    have hy₀ := htest (.inl (upperCell k i, false)) (mem_outerEdges_inl _) (by omega)
    simp only [x, hy₁, hy₀, mul_one]
    omega
  change (∑ i : Fin k,
    (x (.inl (upperCell k i, true)) - x (.inl (upperCell k i, false)))) = 0 at hsum
  simp_rw [hterm] at hsum
  simp at hsum
  omega

theorem no_lower_test (hk : 6 ≤ k) :
    ¬ LowerTest (graph k) (k : ℤ) 3 (outerEdges k) (residues k) := by
  rintro ⟨y, hy, htest⟩
  let x : Edge k → ℤ := fun e => residues k e - (k : ℤ) * y e
  have hx : Lift (graph k) (k : ℤ) (residues k) x := lift_from_selector (canonical_residues hk) hy
  have hsum := boundary_odd_cut hx.1.1 false
  have hterm (i : Fin k) :
      x (.inl (lowerCell k i, true)) - x (.inl (lowerCell k i, false)) = 1 := by
    have ho := outer_residue_values hk (lowerCell k i, true)
    have he := outer_residue_values hk (lowerCell k i, false)
    have hlt : ¬(lowerCell k i).val < k := by simp [lowerCell]
    simp only [hlt, if_false, if_true, Bool.false_eq_true] at ho he
    have hy₁ := htest (.inl (lowerCell k i, true)) (mem_outerEdges_inl _) (by omega)
    have hy₀ := htest (.inl (lowerCell k i, false)) (mem_outerEdges_inl _) (by omega)
    simp only [x, hy₁, hy₀, mul_zero, sub_zero]
    omega
  change (∑ i : Fin k,
    (x (.inl (lowerCell k i, true)) - x (.inl (lowerCell k i, false)))) = 0 at hsum
  simp_rw [hterm] at hsum
  simp at hsum
  omega

theorem no_direct_lift (hk : 6 ≤ k) :
    ¬ DirectLift (graph k) (k : ℤ) 3 (outerEdges k) (residues k) := by
  intro h
  have hs := (directLift_iff (outerEdges_nonempty (by omega)) (flow_outer_cycle k)
    (canonical_residues hk) (by omega) (shift_no_zero hk)).mp h
  exact hs.elim (no_upper_test hk) (no_lower_test hk)

end ModularFlowLifting
