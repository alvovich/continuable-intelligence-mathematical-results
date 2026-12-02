import FranklCoatom.Family

/-! # Feasible tag counts and the exact minimum -/

namespace FranklCoatom

open Finset

/-- The actual core trace of the constructed family at an outside set. -/
def trace {n m : ℕ} (blocks : Fin m → Finset (Fin n)) (tag : Finset (Fin m)) :
    Finset (Finset (Fin n)) :=
  univ.filter fun core ↦ tag.disjSum core ∈ family blocks

/-- At an occupied label, the trace is the prescribed fiber. -/
theorem trace_at_label {n m : ℕ} (two_le : 2 ≤ m) (blocks : Fin m → Finset (Fin n))
    (tag : FiberLabel m) : trace blocks (outside tag) = coreSets blocks tag := by
  ext core
  simpa only [trace, mem_filter, mem_univ, true_and, fiberEmbedding_apply] using
    (mem_family_at_iff two_le blocks tag core)

/-- Outside sets other than the designated labels have empty traces. -/
theorem trace_empty_off_labels {n m : ℕ} (blocks : Fin m → Finset (Fin n))
    {tag : Finset (Fin m)} (absent : ∀ label : FiberLabel m, outside label ≠ tag) :
    trace blocks tag = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro core mem
  have h := (mem_filter.mp mem).2
  obtain ⟨label, _, hlabel⟩ := mem_biUnion.mp h
  obtain ⟨s, _, equal⟩ := mem_map.mp hlabel
  have tag_eq : outside label = tag := by
    simpa using congrArg Finset.toLeft equal
  exact absent label tag_eq

/-- The restricted trace condition with cardinality cutoff `d`. -/
def Admissible {n m : ℕ} (d : ℕ) (blocks : Fin m → Finset (Fin n)) : Prop :=
  ∀ tag : Finset (Fin m), trace blocks tag = univ ∨
    ∀ core ∈ trace blocks tag, core.Nonempty → d ≤ core.card

/-- All actual traces meet the restriction if the chosen blocks do. -/
theorem admissible_of_block_size {n m d : ℕ} (two_le : 2 ≤ m) (size_le : d ≤ n)
    {blocks : Fin m → Finset (Fin n)} (size_bound : ∀ j, d ≤ (blocks j).card) :
    Admissible d blocks := by
  intro tag
  by_cases h : ∃ label : FiberLabel m, outside label = tag
  · obtain ⟨label, rfl⟩ := h
    rw [trace_at_label two_le blocks label]
    cases label with
    | none =>
      right
      intro core mem ne
      simp only [coreSets, mem_insert, mem_singleton] at mem
      rcases mem with rfl | rfl
      · exact (ne.ne_empty rfl).elim
      · simpa using size_le
    | some label =>
      cases label with
      | none => exact Or.inl rfl
      | some j =>
        right
        intro core mem ne
        simp only [coreSets, mem_insert, mem_singleton] at mem
        rcases mem with rfl | rfl | rfl
        · exact (ne.ne_empty rfl).elim
        · exact size_bound j
        · simpa using size_le
  · right
    rw [trace_empty_off_labels blocks (fun label eq ↦ h ⟨label, eq⟩)]
    simp

/-- A strict-minority certificate in the specified class of coatom-fiber families. -/
def Certificate {n m : ℕ} (d : ℕ) (blocks : Fin m → Finset (Fin n)) : Prop :=
  ProperBlocks blocks ∧ (∀ j, d ≤ (blocks j).card) ∧
    (∀ x : Fin n, 2 * frequency (family blocks) (Sum.inr x) < (family blocks).card)

/-- The incidence capacity is necessary and sufficient at each specified tag count. -/
theorem certificate_iff {n m d : ℕ} (positive : 0 < d) (proper_size : d < n) (two_le : 2 ≤ m) :
    (∃ blocks : Fin m → Finset (Fin n), Certificate d blocks) ↔
      m * d ≤ n * ((m - 1) / 2) := by
  have n_pos := positive.trans proper_size
  constructor
  · rintro ⟨blocks, proper, size_bound, minority⟩
    exact incidence_necessary blocks size_bound ((strict_core_iff n_pos two_le proper).mp minority)
  · intro capacity
    let blocks := residueBlock (m := m) (d := d) n_pos
    have card_blocks (j : Fin m) : (blocks j).card = d :=
      residueBlock_card n_pos proper_size.le j
    have proper : ProperBlocks blocks := by
      intro j
      constructor
      · exact card_pos.mp ((card_blocks j).symm ▸ positive)
      · intro equal
        have eq : d = n := calc
          d = (blocks j).card := (card_blocks j).symm
          _ = n := by simp [equal]
        exact proper_size.ne eq
    exact ⟨blocks, proper, fun j ↦ (card_blocks j).ge,
      (strict_core_iff n_pos two_le proper).mpr (residueBlock_degree_le n_pos capacity)⟩

/-- The exact minimizing tag count is attained by the consecutive residue blocks. -/
theorem minimumTags_attained {n d : ℕ} (positive : 0 < d) (subhalf : 2 * d < n) :
    ∃ blocks : Fin (minimumTags n d) → Finset (Fin n), Certificate d blocks := by
  have proper_size : d < n := by omega
  have two_le : 2 ≤ minimumTags n d := (by decide : 2 ≤ 3).trans (minimumTags_three_le n d)
  exact (certificate_iff positive proper_size two_le).mpr (minimumTags_capacity positive subhalf)

/-- No certificate of the given type can use fewer tags. -/
theorem minimumTags_optimal {n d m : ℕ} (positive : 0 < d) (subhalf : 2 * d < n)
    (two_le : 2 ≤ m) {blocks : Fin m → Finset (Fin n)} (certificate : Certificate d blocks) :
    minimumTags n d ≤ m := by
  have proper_size : d < n := by omega
  exact minimumTags_le positive subhalf (Nat.zero_lt_of_lt two_le)
    ((certificate_iff positive proper_size two_le).mp ⟨blocks, certificate⟩)

/-- The tag condition is equivalent to the exact minimum family size. -/
theorem minimum_family_card {n d m : ℕ} (positive : 0 < d) (subhalf : 2 * d < n)
    (two_le : 2 ≤ m) {blocks : Fin m → Finset (Fin n)} (certificate : Certificate d blocks) :
    2 + 3 * minimumTags n d + 2 ^ n ≤ (family blocks).card := by
  have n_pos : 0 < n := by omega
  rw [family_card n_pos two_le certificate.1]
  have h := minimumTags_optimal positive subhalf two_le certificate
  omega

/-- A minimizing family realizes the trace restriction, size law and both frequency properties. -/
theorem sharp_family {n d : ℕ} (positive : 0 < d) (subhalf : 2 * d < n) :
    ∃ blocks : Fin (minimumTags n d) → Finset (Fin n),
      Certificate d blocks ∧ Admissible d blocks ∧
        (family blocks).card = 2 + 3 * minimumTags n d + 2 ^ n ∧
        (∀ x, (family blocks).card ≤ 2 * frequency (family blocks) (Sum.inl x)) := by
  obtain ⟨blocks, certificate⟩ := minimumTags_attained positive subhalf
  have two_le : 2 ≤ minimumTags n d := (by decide : 2 ≤ 3).trans (minimumTags_three_le n d)
  have n_pos : 0 < n := by omega
  have size_le : d ≤ n := by omega
  exact ⟨blocks, certificate, admissible_of_block_size two_le size_le certificate.2.1,
    family_card n_pos two_le certificate.1, tag_abundant n_pos two_le certificate.1⟩

/-- Three tags suffice exactly when the core can accommodate three disjoint blocks. -/
theorem minimumTags_eq_three_iff {n d : ℕ} (positive : 0 < d) (subhalf : 2 * d < n) :
    minimumTags n d = 3 ↔ 3 * d ≤ n := by
  constructor
  · intro eq
    have h := minimumTags_capacity positive subhalf
    rw [eq] at h
    simpa using h
  · intro h
    have hm := minimumTags_le positive subhalf (by decide : 0 < 3) (by simpa using h)
    exact le_antisymm hm (minimumTags_three_le n d)

end FranklCoatom
