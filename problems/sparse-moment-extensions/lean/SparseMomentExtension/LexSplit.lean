import SparseMomentExtension.LexGraph

/-!
# The exposed integral lattice of every lexicographic prefix splits
-/

open Finset

namespace SparseMomentExtension

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

section

variable {a : κ → ℕ} {w : κ → ℤ} {b : ℤ} [Fintype (ExposedPrefix a w b)]

omit [Fintype (ExposedPrefix a w b)] in
private theorem same_block_mem_lexEdgeLattice
    (hglobal : ∀ z, IsLexPrefix a z → exponentScore w z ≤ b)
    (x y : ExposedPrefix a w b) (t : κ)
    (hx : LexBlock a t x.val.val) (hy : LexBlock a t y.val.val) :
    (fun j ↦ (x.val.val j : ℤ) - (y.val.val j : ℤ)) ∈ lexEdgeLattice a w b := by
  let W := tailMaximum w t
  have hmax (j : κ) (hj : j ∈ lexTail t) : w j ≤ W :=
    le_tailMaximum w (by simpa [lexTail] using hj)
  obtain ⟨p, hp, hxp, hpw⟩ := active_lexBlock_allocation_maximal a x.val.val t w W b
    hglobal hx x.property hmax (tailMaximum_attained w t)
  obtain ⟨q, hq, hyq, hqw⟩ := active_lexBlock_allocation_maximal a y.val.val t w W b
    hglobal hy y.property hmax (tailMaximum_attained w t)
  let diff : κ → ℤ := fun j ↦ (x.val.val j : ℤ) - (y.val.val j : ℤ)
  have hdiff (j : κ) : diff j = (p j : ℤ) - (q j : ℤ) := by simp [diff, hxp, hyq]
  change diff ∈ _
  by_cases hpos : 1 < strictTailDegree a t
  · apply tied_support_mem_lexEdgeLattice a w b t ⟨x, hx⟩ hpos diff
    · intro j hj
      by_cases hpj : p j = 0
      · have hqj : q j ≠ 0 := fun h ↦ hj (by simp [hdiff, hpj, h])
        exact ⟨by simpa [lexTail] using hq.1 j hqj, hqw j hqj⟩
      · exact ⟨by simpa [lexTail] using hp.1 j hpj, hpw j hpj⟩
    · simp [Finset.sum_congr rfl (fun i _ ↦ hdiff i), Finset.sum_sub_distrib,
        ← Nat.cast_sum, hp.2, hq.2]
  · have hz : strictTailDegree a t - 1 = 0 := by omega
    have zero_allocation (s : κ → ℕ) (h : IsAllocation (lexTail t) (strictTailDegree a t - 1) s)
        (j : κ) : s j = 0 := by
      have hs : s j ≤ ∑ i, s i := Finset.single_le_sum
        (fun i _ ↦ Nat.zero_le (s i)) (Finset.mem_univ j)
      rw [h.2, hz] at hs
      exact Nat.eq_zero_of_le_zero hs
    have hd0 : diff = 0 := by
      ext j
      simp [hdiff, zero_allocation p hp, zero_allocation q hq]
    rw [hd0]
    exact Submodule.zero_mem _

omit [Fintype (ExposedPrefix a w b)] in
private theorem prefix_has_last_level
    [Finite (ExposedPrefix a w b)] [Nonempty (ExposedPrefix a w b)] :
    ∃ ref : ExposedPrefix a w b, ∀ x : ExposedPrefix a w b,
      prefixLevel a x.val ≤ prefixLevel a ref.val := by
  classical
  let := Fintype.ofFinite (ExposedPrefix a w b)
  let s := Finset.univ.image (fun x : ExposedPrefix a w b ↦ prefixLevel a x.val)
  have hs : s.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty (ExposedPrefix a w b)›
    exact ⟨prefixLevel a x.val, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨ref, _, href⟩ := Finset.mem_image.mp (Finset.max'_mem s hs)
  refine ⟨ref, fun x ↦ ?_⟩
  rw [href]
  exact Finset.le_max' s _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)

omit [Fintype (ExposedPrefix a w b)] in
private theorem later_tied_mem_lexEdgeLattice
    (hglobal : ∀ z, IsLexPrefix a z → exponentScore w z ≤ b)
    (x y : ExposedPrefix a w b) (t : κ)
    (hx : LexBlock a t x.val.val) (hy : (t : WithTop κ) < prefixLevel a y.val)
    (ht : w t = tailMaximum w t) :
    (fun j ↦ (x.val.val j : ℤ) - (y.val.val j : ℤ)) ∈ lexEdgeLattice a w b := by
  let W := tailMaximum w t
  have hW (j : κ) (hj : j ∈ lexTail t) : w j ≤ W :=
    le_tailMaximum w (by simpa [lexTail] using hj)
  have hyl := prefix_later_of_level_lt a y.val t hy
  by_cases hpos : 1 < strictTailDegree a t
  · obtain ⟨hs, hz⟩ := active_lexBlock_difference_tied a x.val.val y.val.val t w W b
      hglobal hx x.property hW ht hyl y.property
    refine tied_support_mem_lexEdgeLattice a w b t ⟨x, hx⟩ hpos _ ?_ hz
    intro j hj
    exact hs j (fun he ↦ hj (by simp [he]))
  · have hpositive := ((lexBlock_iff_allocation a x.val.val t).mp hx).1
    obtain ⟨j, htj, hwj, he⟩ := active_lexBlock_zero_surplus_edge a x.val.val y.val.val t w W b
      hglobal hx x.property hW ht hyl y.property (by omega)
    rw [he]
    exact exposed_between_edge_mem a w b htj ht hwj x y he

private theorem exposed_difference_lattice_split
    (hglobal : ∀ z, IsLexPrefix a z → exponentScore w z ≤ b)
    [Nonempty (ExposedPrefix a w b)] :
    ∃ (ref : ExposedPrefix a w b) (Q : Submodule ℤ (κ → ℤ)),
      IsCompl (rowSynthesis
        (exponentDifference (fun (i : ExposedPrefix a w b) ↦ i.val.val) ref)).range Q := by
  classical
  obtain ⟨ref, href⟩ := prefix_has_last_level (a := a) (w := w) (b := b)
  let I := {t : κ // ActiveBlock a w b t ∧
    (t : WithTop κ) < prefixLevel a ref.val ∧ w t < tailMaximum w t}
  let _ : Fintype I := Fintype.ofFinite I
  let rep (t : I) := Classical.choose t.property.1
  have hrep (t : I) := Classical.choose_spec t.property.1
  let row := exponentDifference (fun (i : ExposedPrefix a w b) ↦ i.val.val) ref
  let B := rowSynthesis (fun t : I ↦ row (rep t))
  let G := lexEdgeGraph a w b
  let D := lexEdgeLattice a w b
  let pivot (t : I) := G.connectedComponentMk t.val
  have hP (t s : I) :
      componentSum G.connectedComponentMk (row (rep t)) (pivot s) = row (rep t) s.val :=
    componentSum_at_pivot a w b s.val s.property.2.2 _
  have hB (t : I) : row (rep t) t.val = 1 ∧ ∀ j < t.val, row (rep t) j = 0 := by
    let W := tailMaximum w t.val
    have hW (j : κ) (hj : j ∈ lexTail t.val) : w j ≤ W :=
      le_tailMaximum w (by simpa [lexTail] using hj)
    exact active_lexBlock_difference_pivot a (rep t).val.val ref.val.val t.val w W b
      hglobal (hrep t) (rep t).property hW (tailMaximum_attained w t.val)
      t.property.2.2 (prefix_later_of_level_lt a ref.val t.val t.property.2.1)
  obtain ⟨Q, hQ⟩ := edgeAndRowLattice_isCompl_of_unitTriangular G (fun t : I ↦ row (rep t)) pivot
    (fun t ↦ (hP t t).trans (hB t).1)
    (fun t s hs ↦ (hP t s).trans ((hB t).2 s.val hs))
  change IsCompl (D ⊔ B.range) Q at hQ
  have hL : D ⊔ B.range = (rowSynthesis row).range := by
    apply le_antisymm
    · apply sup_le (lexEdgeLattice_le_exposed_range hglobal ref)
      rintro _ ⟨v, rfl⟩
      rw [show B v = ∑ t : I, v t • row (rep t) from rowSynthesis_eq_sum _ _]
      exact Submodule.sum_mem _ (fun t _ ↦
        Submodule.smul_mem _ _ (row_mem_synthesis_range row (rep t)))
    · rintro _ ⟨v, rfl⟩
      rw [rowSynthesis_eq_sum]
      apply Submodule.sum_mem
      intro x _
      apply Submodule.smul_mem
      rcases x.val.property with hcut | ⟨t, hxt⟩
      · have htop := (prefixLevel_eq_top_iff a x.val).mpr hcut
        have htr : prefixLevel a ref.val = ⊤ := top_le_iff.mp (htop ▸ href x)
        have hr := (prefixLevel_eq_top_iff a ref.val).mp htr
        have h0 : row x = 0 := by ext j; simp [row, exponentDifference, hcut, hr]
        rw [h0]
        exact Submodule.zero_mem _
      · have hlev := (prefixLevel_eq_coe_iff a x.val t).mpr hxt
        rcases lt_or_eq_of_le (hlev ▸ href x) with hlt | heq
        · rcases lt_or_eq_of_le (le_tailMaximum w (le_refl t)) with hltw | heqw
          · let i : I := ⟨t, ⟨x, hxt⟩, hlt, hltw⟩
            have hsame := same_block_mem_lexEdgeLattice hglobal x (rep i) t hxt (hrep i)
            have he : row x =
                (fun j ↦ (x.val.val j : ℤ) - ((rep i).val.val j : ℤ)) + row (rep i) := by
              ext j
              simp [row, exponentDifference]
            rw [he]
            exact Submodule.add_mem_sup hsame (row_mem_synthesis_range (fun t : I ↦ row (rep t)) i)
          · exact Submodule.mem_sup_left
              (later_tied_mem_lexEdgeLattice hglobal x ref t hxt hlt heqw)
        · have hrefBlock := (prefixLevel_eq_coe_iff a ref.val t).mp heq.symm
          exact Submodule.mem_sup_left (same_block_mem_lexEdgeLattice hglobal x ref t hxt hrefBlock)
  exact ⟨ref, Q, hL ▸ hQ⟩

/-- The exposed exponent lattice of a finite lexicographic prefix is an integral
direct summand. The splitting uses the literal exponent rows including projective scale. -/
theorem exposed_homogenized_lattice_split
    (hglobal : ∀ z, IsLexPrefix a z → exponentScore w z ≤ b) :
    ∃ Q : Submodule ℤ (Option κ → ℤ),
      IsCompl (rowSynthesis (homogenizedExponent
        (fun (i : ExposedPrefix a w b) ↦ i.val.val))).range Q := by
  classical
  by_cases hne : Nonempty (ExposedPrefix a w b)
  · obtain ⟨ref, Q, hQ⟩ := exposed_difference_lattice_split hglobal
    exact homogenized_split_of_difference_split _ ref Q hQ
  · let _ : IsEmpty (ExposedPrefix a w b) := not_nonempty_iff.mp hne
    let A := rowSynthesis (homogenizedExponent (fun (i : ExposedPrefix a w b) ↦ i.val.val))
    have hA : A = 0 := by
      apply LinearMap.ext
      intro x
      obtain rfl : x = 0 := Subsingleton.elim _ _
      simp [A]
    refine ⟨⊤, ?_⟩
    change IsCompl A.range ⊤
    rw [hA, LinearMap.range_zero]
    exact isCompl_bot_top

end

end SparseMomentExtension
