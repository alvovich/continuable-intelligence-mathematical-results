import SparseMomentExtension.WeightedAllocation

/-!
# Exact allocation description of a lexicographic block
-/

open Finset

namespace SparseMomentExtension

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- A fixed-degree exponent whose first improvement over the cutoff is at `t`. -/
def LexBlock (a : κ → ℕ) (t : κ) (x : κ → ℕ) : Prop :=
  (∀ j < t, x j = a j) ∧ a t < x t ∧ (∑ j, x j) = ∑ j, a j

/-- A homogeneous exponent appearing no later than the cutoff in decreasing lex order. -/
def IsLexPrefix (a x : κ → ℕ) : Prop :=
  x = a ∨ ∃ t : κ, LexBlock a t x

/-- The lower exponent bounds of the block indexed by the first improved coordinate. -/
def lexBase (a : κ → ℕ) (t : κ) (j : κ) : ℕ :=
  if j < t then a j else if j = t then a j + 1 else 0

/-- The coordinates available to the surplus degree in the block. -/
def lexTail (t : κ) : Finset κ := Finset.univ.filter (fun j ↦ t ≤ j)

/-- The total cutoff degree strictly after the first improved coordinate. -/
def strictTailDegree (a : κ → ℕ) (t : κ) : ℕ :=
  ∑ j, if t < j then a j else 0

theorem lexBase_sum_add_strictTailDegree (a : κ → ℕ) (t : κ) :
    (∑ j, lexBase a t j) + strictTailDegree a t = (∑ j, a j) + 1 := by
  classical
  let u : κ → ℕ := Pi.single t 1
  unfold strictTailDegree
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ j, (a j + u j) := by
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy j t with hj | rfl | hj
      · have hne : j ≠ t := ne_of_lt hj
        simp [lexBase, hj, not_lt_of_ge hj.le, u, hne]
      · simp [lexBase, u]
      · have hne : j ≠ t := ne_of_gt hj
        simp [lexBase, hj, not_lt_of_ge hj.le, u, hne]
    _ = _ := by simp [Finset.sum_add_distrib, u]

/-- The block is feasible exactly by assigning its remaining degree to the suffix. -/
theorem lexBlock_iff_allocation (a x : κ → ℕ) (t : κ) :
    LexBlock a t x ↔
      0 < strictTailDegree a t ∧ ∃ p : κ → ℕ,
        IsAllocation (lexTail t) (strictTailDegree a t - 1) p ∧
          x = lexBase a t + p := by
  have hsum := lexBase_sum_add_strictTailDegree a t
  constructor
  · rintro ⟨hprefix, hcoord, hdegree⟩
    let p j := x j - lexBase a t j
    have hle (j : κ) : lexBase a t j ≤ x j := by
      rcases lt_trichotomy j t with hj | rfl | hj
      · simp [lexBase, hj, hprefix j hj]
      · simpa [lexBase] using hcoord
      · simp [lexBase, not_lt_of_ge hj.le, ne_of_gt hj]
    have hdecomp (j : κ) : lexBase a t j + p j = x j :=
      Nat.add_sub_of_le (hle j)
    have hsum' : (∑ j, lexBase a t j) + ∑ j, p j = ∑ j, a j := by
      rw [← Finset.sum_add_distrib, ← hdegree]
      exact Finset.sum_congr rfl (fun j _ ↦ hdecomp j)
    refine ⟨by omega, p, ⟨?_, by omega⟩, funext (fun j ↦ (hdecomp j).symm)⟩
    intro j hp
    have hj : t ≤ j := by
      by_contra! h
      exact hp (by simp [p, lexBase, h, hprefix j h])
    simpa [lexTail] using hj
  · rintro ⟨hpositive, p, hp, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      have hpj : p j = 0 := by
        by_contra! h
        exact (not_le_of_gt hj) (by simpa [lexTail] using hp.1 j h)
      simp [lexBase, hj, hpj]
    · simp only [Pi.add_apply, lexBase, lt_self_iff_false, if_false, if_true]
      omega
    · simp only [Pi.add_apply, Finset.sum_add_distrib, hp.2]
      omega

/-- Every exponent in a lexicographic block is obtained at its first improvement.
Consequently lexicographic blocks cannot overlap. -/
theorem lexBlock_index_unique {a x : κ → ℕ} {s t : κ}
    (hs : LexBlock a s x) (ht : LexBlock a t x) : s = t := by
  rcases lt_trichotomy s t with h | rfl | h
  · exact False.elim (Nat.ne_of_gt hs.2.1 (ht.1 s h))
  · rfl
  · exact False.elim (Nat.ne_of_gt ht.2.1 (hs.1 t h))

end SparseMomentExtension
