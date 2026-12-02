import SparseMomentExtension.LexBlock

/-!
# The tail in an exposed lexicographic block
-/

namespace SparseMomentExtension

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- Exposing weight of a monomial exponent. -/
def exponentScore (w : κ → ℤ) (x : κ → ℕ) : ℤ :=
  ∑ j, w j * (x j : ℤ)

omit [LinearOrder κ] in
theorem exponentScore_add (w : κ → ℤ) (x y : κ → ℕ) :
    exponentScore w (x + y) = exponentScore w x + exponentScore w y := by
  simp [exponentScore, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- A positive allocation in an exposed lexicographic block uses only maximizing
suffix coordinates. The exact witness for the upper bound is concentration on one
maximizing suffix coordinate, which remains in the same lexicographic block. -/
theorem active_lexBlock_allocation_maximal
    (a x : κ → ℕ) (t : κ) (w : κ → ℤ) (W b : ℤ)
    (hglobal : ∀ y, IsLexPrefix a y → exponentScore w y ≤ b)
    (hx : LexBlock a t x) (hscore : exponentScore w x = b)
    (hW : ∀ j ∈ lexTail t, w j ≤ W)
    (hatt : ∃ j ∈ lexTail t, w j = W) :
    ∃ p, IsAllocation (lexTail t) (strictTailDegree a t - 1) p ∧
      x = lexBase a t + p ∧ (∀ j, p j ≠ 0 → w j = W) := by
  classical
  obtain ⟨hpositive, p, hp, hxp⟩ := (lexBlock_iff_allocation a x t).mp hx
  obtain ⟨k, hk, hkw⟩ := hatt
  let q : κ → ℕ := Pi.single k (strictTailDegree a t - 1)
  have hq : IsAllocation (lexTail t) (strictTailDegree a t - 1) q := by
    refine ⟨?_, by simp [q]⟩
    intro j hj
    by_cases he : j = k
    · exact he ▸ hk
    · exact False.elim (hj (by simp [q, he]))
  have hqw : exponentScore w q = W * ((strictTailDegree a t - 1 : ℕ) : ℤ) :=
    (allocation_weight_eq_iff _ _ _ _ _ hW hq).mpr (fun j hj ↦ by
      by_cases he : j = k
      · exact he ▸ hkw
      · exact False.elim (hj (by simp [q, he])))
  let y : κ → ℕ := lexBase a t + q
  have hy : LexBlock a t y :=
    (lexBlock_iff_allocation a y t).mpr ⟨hpositive, q, hq, rfl⟩
  have hl := hglobal y (Or.inr ⟨t, hy⟩)
  rw [← hscore, hxp] at hl
  simp only [y, exponentScore_add, hqw] at hl
  have hu : exponentScore w p ≤ W * ((strictTailDegree a t - 1 : ℕ) : ℤ) := by
    unfold exponentScore
    rw [← hp.2, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hpj : p j = 0
    · simp [hpj]
    · exact mul_le_mul_of_nonneg_right (hW j (hp.1 j hpj)) (Int.natCast_nonneg _)
  exact ⟨p, hp, hxp, (allocation_weight_eq_iff _ _ _ _ _ hW hp).mp
    (le_antisymm hu (le_of_add_le_add_left hl))⟩

/-- When the first improved coordinate is strictly below the maximum tail weight,
the difference with any later retained exponent has a unit pivot there and all
earlier entries vanish. -/
theorem active_lexBlock_difference_pivot
    (a x y : κ → ℕ) (t : κ) (w : κ → ℤ) (W b : ℤ)
    (hglobal : ∀ z, IsLexPrefix a z → exponentScore w z ≤ b)
    (hx : LexBlock a t x) (hscore : exponentScore w x = b)
    (hW : ∀ j ∈ lexTail t, w j ≤ W)
    (hatt : ∃ j ∈ lexTail t, w j = W)
    (hlt : w t < W)
    (hy : y = a ∨ ∃ s, t < s ∧ LexBlock a s y) :
    (x t : ℤ) - (y t : ℤ) = 1 ∧
    ∀ j < t, (x j : ℤ) - (y j : ℤ) = 0 := by
  obtain ⟨p, _, hxp, hpw⟩ :=
    active_lexBlock_allocation_maximal a x t w W b hglobal hx hscore hW hatt
  have hpt : p t = 0 := by
    by_contra! hp
    exact (ne_of_lt hlt) (hpw t hp)
  have hy' (j : κ) (hj : j ≤ t) : y j = a j := by
    rcases hy with rfl | ⟨s, hs, hys⟩
    · rfl
    · exact hys.1 j (lt_of_le_of_lt hj hs)
  refine ⟨?_, fun j hj ↦ by simp [hx.1 j hj, hy' j hj.le]⟩
  rw [hy' t le_rfl, hxp]
  simp [lexBase, hpt]

/-- When the first improved coordinate itself has maximum tail weight, an equally
exposed later exponent differs from it only on maximum-weight tail coordinates. -/
theorem active_lexBlock_difference_tied
    (a x y : κ → ℕ) (t : κ) (w : κ → ℤ) (W b : ℤ)
    (hglobal : ∀ z, IsLexPrefix a z → exponentScore w z ≤ b)
    (hx : LexBlock a t x) (hscore : exponentScore w x = b)
    (hW : ∀ j ∈ lexTail t, w j ≤ W)
    (hwt : w t = W)
    (hy : y = a ∨ ∃ s, t < s ∧ LexBlock a s y)
    (hyscore : exponentScore w y = b) :
    (∀ j, x j ≠ y j → t ≤ j ∧ w j = W) ∧
      (∑ j, ((x j : ℤ) - (y j : ℤ))) = 0 := by
  obtain ⟨p, _, hxp, hpw⟩ :=
    active_lexBlock_allocation_maximal a x t w W b hglobal hx hscore hW
      ⟨t, by simp [lexTail], hwt⟩
  have hyprefix (j : κ) (hj : j < t) : y j = a j := by
    rcases hy with rfl | ⟨s, hs, hys⟩
    · rfl
    · exact hys.1 j (lt_trans hj hs)
  have hydeg : (∑ j, y j) = ∑ j, a j := by
    rcases hy with rfl | ⟨s, _, hys⟩
    · rfl
    · exact hys.2.2
  let common j := if j < t then a j else 0
  let tail (z : κ → ℕ) j := if j < t then 0 else z j
  have hdecomp (z : κ → ℕ) (hz : ∀ j < t, z j = a j) : z = common + tail z := by
    ext j
    by_cases hj : j < t
    · simp [common, tail, hj, hz j hj]
    · simp [common, tail, hj]
  have hxd := hdecomp x hx.1
  have hyd := hdecomp y hyprefix
  let N := ∑ j, tail x j
  have hsum' (z : κ → ℕ) (hz : z = common + tail z) :
      (∑ j, z j) = (∑ j, common j) + ∑ j, tail z j := by
    calc
      _ = ∑ j, (common j + tail z j) := Finset.sum_congr rfl (fun j _ ↦ congrFun hz j)
      _ = _ := Finset.sum_add_distrib
  have hsumy : (∑ j, tail y j) = N := by
    have heq := hydeg.trans hx.2.2.symm
    rw [hsum' y hyd, hsum' x hxd] at heq
    exact Nat.add_left_cancel heq
  have hins (z : κ → ℕ) (j : κ) (hj : tail z j ≠ 0) : j ∈ lexTail t := by
    by_contra! hh
    have hjt : j < t := by simpa [lexTail, not_le] using hh
    exact hj (by simp [tail, hjt])
  have hxa : IsAllocation (lexTail t) N (tail x) := ⟨hins x, rfl⟩
  have hya : IsAllocation (lexTail t) N (tail y) := ⟨hins y, hsumy⟩
  have hxw (j : κ) (hj : tail x j ≠ 0) : w j = W := by
    have hjt : t ≤ j := by simpa [lexTail] using hins x j hj
    rcases eq_or_lt_of_le hjt with rfl | hjt'
    · exact hwt
    · apply hpw j
      have hxj := congrFun hxp j
      simp only [Pi.add_apply, lexBase, not_lt_of_ge hjt, ne_of_gt hjt', if_false,
        zero_add] at hxj
      simpa [tail, not_lt_of_ge hjt, hxj] using hj
  have hweights : exponentScore w (tail x) = exponentScore w (tail y) := by
    have he : exponentScore w x = exponentScore w y := hscore.trans hyscore.symm
    have hxs := (congrArg (exponentScore w) hxd).trans (exponentScore_add w common (tail x))
    have hys := (congrArg (exponentScore w) hyd).trans (exponentScore_add w common (tail y))
    omega
  have hyw : ∀ j, tail y j ≠ 0 → w j = W :=
    (allocation_weight_eq_iff _ _ _ _ _ hW hya).mp
      (hweights.symm.trans ((allocation_weight_eq_iff _ _ _ _ _ hW hxa).mpr hxw))
  refine ⟨?_, by simp [Finset.sum_sub_distrib, ← Nat.cast_sum, hx.2.2, hydeg]⟩
  intro j hneq
  have hjt : t ≤ j := by
    by_contra! hj
    exact hneq ((hx.1 j hj).trans (hyprefix j hj).symm)
  refine ⟨hjt, ?_⟩
  by_cases hxj : x j = 0
  · apply hyw j
    simpa [tail, not_lt_of_ge hjt, hxj] using (Ne.symm hneq)
  · apply hxw j
    simpa [tail, not_lt_of_ge hjt] using hxj

/-- With zero surplus and a tied first improved coordinate, the difference with
any later exposed exponent is one coordinate edge. -/
theorem active_lexBlock_zero_surplus_edge
    (a x y : κ → ℕ) (t : κ) (w : κ → ℤ) (W b : ℤ)
    (hglobal : ∀ z, IsLexPrefix a z → exponentScore w z ≤ b)
    (hx : LexBlock a t x) (hscore : exponentScore w x = b)
    (hW : ∀ j ∈ lexTail t, w j ≤ W)
    (hwt : w t = W)
    (hy : y = a ∨ ∃ s, t < s ∧ LexBlock a s y)
    (hyscore : exponentScore w y = b)
    (hzero : strictTailDegree a t = 1) :
    ∃ j, t < j ∧ w j = W ∧
      (fun i ↦ (x i : ℤ) - (y i : ℤ)) = coordinateEdge t j := by
  classical
  obtain ⟨_, p, hp, hxp⟩ := (lexBlock_iff_allocation a x t).mp hx
  have hp0 (j : κ) : p j = 0 := by
    have hsum := hp.2
    rw [hzero] at hsum
    have hj : p j ≤ ∑ k, p k := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (p i))
      (Finset.mem_univ j)
    omega
  have hpzero : p = 0 := funext hp0
  have hxb : x = lexBase a t := by simpa [hpzero] using hxp
  have hyprefix (j : κ) (hj : j ≤ t) : y j = a j := by
    rcases hy with rfl | ⟨s, hs, hys⟩
    · rfl
    · exact hys.1 j (lt_of_le_of_lt hj hs)
  have hydeg : (∑ j, y j) = ∑ j, a j := by
    rcases hy with rfl | ⟨s, _, hys⟩
    · rfl
    · exact hys.2.2
  let ytail j := if t < j then y j else 0
  have hyt : (∑ j, ytail j) = 1 := by
    have hsc (z : κ → ℕ) :
        (∑ j, z j) = (∑ j, if j ≤ t then z j else 0) + ∑ j, if t < j then z j else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ≤ t
      · simp [hj, not_lt_of_ge hj]
      · simp [hj, lt_of_not_ge hj]
    have hpre : (∑ j, if j ≤ t then y j else 0) = ∑ j, if j ≤ t then a j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ≤ t
      · simp [hj, hyprefix j hj]
      · simp [hj]
    rw [hsc y, hsc a, hpre] at hydeg
    exact (Nat.add_left_cancel hydeg).trans hzero
  have hex : ∃ j, ytail j ≠ 0 := by
    by_contra! h
    simp [h] at hyt
  obtain ⟨j, hj⟩ := hex
  have hjt : t < j := by
    by_contra! hn
    exact hj (by simp [ytail, not_lt_of_ge hn])
  have hytj : ytail j = 1 := by
    have hjle : ytail j ≤ ∑ k, ytail k :=
      Finset.single_le_sum (fun i _ ↦ Nat.zero_le (ytail i)) (Finset.mem_univ j)
    omega
  have hyj : y j = 1 := by simpa [ytail, hjt] using hytj
  have hrest : (∑ k ∈ Finset.univ.erase j, ytail k) = 0 := by
    have he := Finset.sum_erase_add Finset.univ ytail (Finset.mem_univ j)
    omega
  have hother (k : κ) (hk : k ≠ j) (htk : t < k) : y k = 0 := by
    have hlo : ytail k ≤ ∑ i ∈ Finset.univ.erase j, ytail i :=
      Finset.single_le_sum (fun i _ ↦ Nat.zero_le (ytail i)) (by simp [hk])
    simpa [ytail, htk] using Nat.eq_zero_of_le_zero (hlo.trans_eq hrest)
  have hxj : x j = 0 := by simp [hxb, lexBase, not_lt_of_ge hjt.le, ne_of_gt hjt]
  have hwj := (active_lexBlock_difference_tied a x y t w W b
    hglobal hx hscore hW hwt hy hyscore).1 j (by simp [hxj, hyj])
  refine ⟨j, hjt, hwj.2, ?_⟩
  ext i
  rcases lt_trichotomy i t with hit | rfl | hti
  · have hiv : i ≠ j := ne_of_lt (lt_trans hit hjt)
    simp [hx.1 i hit, hyprefix i hit.le, coordinateEdge, ne_of_lt hit, hiv]
  · simp [hxb, lexBase, hyprefix _ le_rfl, coordinateEdge, ne_of_lt hjt]
  · rcases eq_or_ne i j with rfl | hin
    · simp [hxj, hyj, coordinateEdge, ne_of_gt hjt]
    · simp [hxb, lexBase, not_lt_of_ge hti.le, ne_of_gt hti,
        hother i hin hti, coordinateEdge, hin]

end SparseMomentExtension
