import SparseMomentExtension.LexMaximal
import Mathlib.Order.WithBotTop
import Mathlib.Data.Finset.Max

/-!
# The finite exponent family and exposed levels of a lexicographic prefix
-/

open Finset

namespace SparseMomentExtension

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

theorem prefix_degree {a x : κ → ℕ} (hx : IsLexPrefix a x) :
    (∑ j, x j) = ∑ j, a j := by
  rcases hx with rfl | ⟨t, ht⟩
  · rfl
  · exact ht.2.2

/-- Degree-bounded, decreasing lexicographic prefix of the cutoff exponent. -/
def PrefixExponent (a : κ → ℕ) := {x : κ → ℕ // IsLexPrefix a x}

instance (a : κ → ℕ) : Finite (PrefixExponent a) := by
  classical
  let f (x : PrefixExponent a) (j : κ) : Fin ((∑ i, a i) + 1) := ⟨x.val j, by
    have hl : x.val j ≤ ∑ i, x.val i :=
      Finset.single_le_sum (fun i _ ↦ Nat.zero_le (x.val i)) (Finset.mem_univ j)
    rw [prefix_degree x.property] at hl
    exact Nat.lt_succ_of_le hl⟩
  exact Finite.of_injective f (fun x y h ↦ Subtype.ext (funext fun j ↦
    congrArg Fin.val (congrFun h j)))

/-- An exponent in the exact exposed slice of a lexicographic prefix. -/
def ExposedPrefix (a : κ → ℕ) (w : κ → ℤ) (b : ℤ) :=
  {x : PrefixExponent a // exponentScore w x.val = b}

instance (a : κ → ℕ) (w : κ → ℤ) (b : ℤ) : Finite (ExposedPrefix a w b) :=
  Finite.of_injective Subtype.val Subtype.val_injective

/-- The cutoff is the final level. Every other exponent is at its unique first improvement. -/
noncomputable def prefixLevel (a : κ → ℕ) (x : PrefixExponent a) : WithTop κ := by
  classical
  exact if h : x.val = a then ⊤ else
    (Classical.choose (x.property.resolve_left h) : κ)

theorem prefixLevel_eq_top_iff (a : κ → ℕ) (x : PrefixExponent a) :
    prefixLevel a x = ⊤ ↔ x.val = a := by
  classical
  by_cases h : x.val = a <;> simp [prefixLevel, h]

theorem prefixLevel_eq_coe_iff (a : κ → ℕ) (x : PrefixExponent a) (t : κ) :
    prefixLevel a x = (t : WithTop κ) ↔ LexBlock a t x.val := by
  classical
  by_cases h : x.val = a
  · simp [prefixLevel, h, LexBlock]
  · have hblock := Classical.choose_spec (x.property.resolve_left h)
    constructor
    · intro hcte
      have ht : Classical.choose (x.property.resolve_left h) = t := by
        simpa [prefixLevel, h] using hcte
      exact ht ▸ hblock
    · intro ht
      simp [prefixLevel, h, lexBlock_index_unique hblock ht]

/-- An exponent at a strictly later lexicographic level has the common cutoff
coordinates through the specified first improvement. -/
theorem prefix_later_of_level_lt (a : κ → ℕ) (y : PrefixExponent a) (t : κ)
    (h : (t : WithTop κ) < prefixLevel a y) :
    y.val = a ∨ ∃ s, t < s ∧ LexBlock a s y.val := by
  rcases y.property with hy | ⟨s, hs⟩
  · exact Or.inl hy
  · rw [(prefixLevel_eq_coe_iff a y s).mpr hs] at h
    exact Or.inr ⟨s, WithTop.coe_lt_coe.mp h, hs⟩

/-- Maximum exposing weight of an available suffix. -/
noncomputable def tailMaximum (w : κ → ℤ) (t : κ) : ℤ := by
  classical
  let s := (lexTail t).image w
  have hs : s.Nonempty := ⟨w t, Finset.mem_image.mpr ⟨t, by simp [lexTail], rfl⟩⟩
  exact s.max' hs

theorem le_tailMaximum (w : κ → ℤ) {t j : κ} (hj : t ≤ j) :
    w j ≤ tailMaximum w t := by
  classical
  unfold tailMaximum
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨j, by simpa [lexTail] using hj, rfl⟩

theorem tailMaximum_attained (w : κ → ℤ) (t : κ) :
    ∃ j ∈ lexTail t, w j = tailMaximum w t := by
  classical
  have hm : tailMaximum w t ∈ (lexTail t).image w := by
    unfold tailMaximum
    exact Finset.max'_mem _ _
  exact Finset.mem_image.mp hm

theorem tailMaximum_antitone (w : κ → ℤ) : Antitone (tailMaximum w) := by
  intro s t hst
  obtain ⟨j, hj, hmax⟩ := tailMaximum_attained w t
  have hle : t ≤ j := by simpa [lexTail] using hj
  rw [← hmax]
  exact le_tailMaximum w (hst.trans hle)

end SparseMomentExtension
