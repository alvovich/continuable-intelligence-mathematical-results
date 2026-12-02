import SparseMomentExtension.TernaryCutoffs

/-!
# Matching the rational octic certificate to the full lexicographic column
-/

open MvPolynomial Set

namespace SparseMomentExtension

private def cubicTable : Fin 10 → Exponents :=
  ![(3, 0, 0), (2, 1, 0), (2, 0, 1), (1, 2, 0), (1, 1, 1),
    (1, 0, 2), (0, 3, 0), (0, 2, 1), (0, 1, 2), (0, 0, 3)]

private theorem cubicTable_injective : Function.Injective cubicTable := by decide

private theorem cubicTable_complete_fin :
    ∀ p q r : Fin 4, p.val + q.val + r.val = 3 →
      ∃ i : Fin 10, cubicTable i = (p.val, q.val, r.val) := by decide

private theorem cubicExponent_total (i : Fin 10) :
    (cubicExponent i).1 + (cubicExponent i).2.1 + (cubicExponent i).2.2 = 3 := by
  rw [cubicExponent_coordinates]
  fin_cases i <;> decide

private theorem cubicExponent_surjective (p q r : ℕ) (h : p + q + r = 3) :
    ∃ i : Fin 10, cubicExponent i = (p, q, r) := by
  obtain ⟨i, hi⟩ := cubicTable_complete_fin ⟨p, by omega⟩ ⟨q, by omega⟩ ⟨r, by omega⟩ h
  exact ⟨i, (cubicExponent_coordinates i).trans hi⟩

private theorem quarticExponent_total (i : Index) :
    (quarticExponent i).1 + (quarticExponent i).2.1 + (quarticExponent i).2.2 = 4 := by
  cases i with
  | inl i =>
    have ht := cubicExponent_total i
    simp only [quarticExponent, Sum.elim_inl]
    omega
  | inr j =>
    simp only [quarticExponent, Sum.elim_inr, binaryExponent]
    have hj := j.isLt
    omega

private theorem quarticExponent_injective : Function.Injective quarticExponent := by
  intro i j h
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      congr 1
      apply cubicTable_injective
      unfold cubicTable
      rw [← cubicExponent_coordinates i, ← cubicExponent_coordinates j]
      simp only [quarticExponent, Sum.elim_inl, Prod.mk.injEq] at h
      exact Prod.ext (Nat.add_right_cancel h.1) h.2
    | inr j =>
      have hzero := congrArg Prod.fst h
      simp [quarticExponent, binaryExponent] at hzero
  | inr i =>
    cases j with
    | inl j =>
      have hzero := congrArg Prod.fst h
      simp [quarticExponent, binaryExponent] at hzero
    | inr j =>
      congr 1
      apply Fin.ext
      exact congrArg (fun p : Exponents ↦ p.2.2) h

private theorem quarticExponent_surjective (p q r : ℕ) (h : p + q + r = 4) :
    ∃ i : Index, quarticExponent i = (p, q, r) := by
  by_cases hp : p = 0
  · refine ⟨.inr ⟨r, by omega⟩, ?_⟩
    change (0, 4 - r, r) = (p, q, r)
    exact Prod.ext hp.symm (Prod.ext (show 4 - r = q by omega) rfl)
  · obtain ⟨i, hi⟩ := cubicExponent_surjective (p - 1) q r (by omega)
    refine ⟨.inl i, ?_⟩
    simp only [quarticExponent, Sum.elim_inl, hi]
    exact Prod.ext (by omega) rfl

private def tupleVector (p : Exponents) : Fin 3 → ℕ := ![p.1, p.2.1, p.2.2]

private theorem tupleVector_injective : Function.Injective tupleVector := by
  intro p q h
  exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))

private theorem tupleVector_of_coordinates (v : Fin 3 → ℕ) :
    tupleVector (v 0, v 1, v 2) = v := by
  ext j
  fin_cases j <;> rfl

private theorem lexColumnExponent_injective {κ : Type*} [Fintype κ] [LinearOrder κ]
    (a : κ → ℕ) : Function.Injective (lexColumnExponent a) := by
  intro i j h
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (Subtype.ext h)
    | inr j =>
      change i.val = j.val at h
      exact False.elim (j.property.2 (h ▸ i.property))
  | inr i =>
    cases j with
    | inl j =>
      change i.val = j.val at h
      exact False.elim (i.property.2 (h.symm ▸ j.property))
    | inr j => exact congrArg Sum.inr (Subtype.ext h)

private theorem oldQuartic_degree (i : Index) : (∑ j, tupleVector (quarticExponent i) j) = 4 := by
  rw [ternary_total]
  exact quarticExponent_total i

private noncomputable def quarticOfOld : Index → LexMonomialIndex octicCutoff
  | .inl i => .inl ⟨tupleVector (quarticExponent (.inl i)),
      (octicPrefix_iff _ (oldQuartic_degree (.inl i))).mpr (Nat.zero_lt_succ _)⟩
  | .inr i => .inr ⟨tupleVector (quarticExponent (.inr i)),
      (oldQuartic_degree (.inr i)).trans octicCutoff_degree.symm,
      fun h ↦ (Nat.lt_irrefl 0) ((octicPrefix_iff _ (oldQuartic_degree (.inr i))).mp h)⟩

private theorem quarticOfOld_exponent (i : Index) :
    lexColumnExponent octicCutoff (quarticOfOld i) = tupleVector (quarticExponent i) := by
  cases i <;> rfl

/-- The certificate's ordered column is the actual full quartic column at cutoff xz³. -/
noncomputable def octicColumnEquiv : Index ≃ LexMonomialIndex octicCutoff :=
  Equiv.ofBijective quarticOfOld (by
    constructor
    · intro i j h
      apply quarticExponent_injective
      apply tupleVector_injective
      rw [← quarticOfOld_exponent i, ← quarticOfOld_exponent j, h]
    · intro i
      let v := lexColumnExponent octicCutoff i
      have hv : v 0 + v 1 + v 2 = 4 := by
        rw [← ternary_total]
        cases i with
        | inl j => exact (prefix_degree j.property).trans octicCutoff_degree
        | inr j => exact j.property.1.trans octicCutoff_degree
      obtain ⟨j, hj⟩ := quarticExponent_surjective (v 0) (v 1) (v 2) hv
      refine ⟨j, lexColumnExponent_injective _ ?_⟩
      rw [quarticOfOld_exponent j, hj, tupleVector_of_coordinates])

theorem octicColumnEquiv_monomial (i : Index) :
    lexMonomial octicCutoff (octicColumnEquiv i) = LevelSeven.quarticMonomial i := by
  change MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm (lexColumnExponent octicCutoff (quarticOfOld i))) 1 = _
  rw [quarticOfOld_exponent, ternary_powers_of_tuple]
  rfl

theorem octicColumnEquiv_retained [Fintype (LexMonomialIndex octicCutoff)] (i : Index) :
    octicColumnEquiv i ∈ lexRetained octicCutoff ↔ i ∈ LevelSeven.retained := by
  classical
  change quarticOfOld i ∈ lexRetained octicCutoff ↔ i ∈ LevelSeven.retained
  cases i with
  | inl i =>
    constructor
    · intro _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · intro _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, rfl⟩⟩
  | inr i => simp [quarticOfOld, lexRetained, LevelSeven.retained]

end SparseMomentExtension
