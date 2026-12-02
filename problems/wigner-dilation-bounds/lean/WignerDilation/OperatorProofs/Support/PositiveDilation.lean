import WignerDilation.Support.MinimumGramFactor
import WignerDilation.OperatorProofs.Support.CommutingProjectionAtoms

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Positive binary weights and a genuine common commuting projection dilation -/

namespace WignerDilation.OperatorProofs.Support.PositiveDilation

open scoped BigOperators ComplexOrder
open Matrix

noncomputable section

variable {𝕜 Q : Type*} [RCLike 𝕜] [Fintype Q] [DecidableEq Q]

/-- A family of effects has one common positive binary witness. -/
def Compatible {m : ℕ} (P : Fin m → Matrix Q Q 𝕜) : Prop :=
  ∃ W : (Fin m → Bool) → Matrix Q Q 𝕜,
    (∀ b, (W b).PosSemidef) ∧ (∑ b, W b) = 1 ∧
      ∀ a, (∑ b, if b a then W b else 0) = P a

omit [Fintype Q] in
/-- Positivity and contraction are conclusions of a common binary witness, not extra assumptions. -/
theorem compatible_effects {m : ℕ} (P : Fin m → Matrix Q Q 𝕜) (h : Compatible P) :
    ∀ a, (P a).PosSemidef ∧ (1 - P a).PosSemidef := by
  obtain ⟨W, hW, hw, hp⟩ := h
  intro a
  constructor
  · rw [← hp a]
    apply Matrix.posSemidef_sum
    intro b _
    split_ifs
    · exact hW b
    · exact Matrix.PosSemidef.zero
  · have he : 1 - P a = ∑ b, if b a then 0 else W b := by
      rw [← hw, ← hp a, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro b _
      split_ifs <;> simp
    rw [he]
    apply Matrix.posSemidef_sum
    intro b _
    split_ifs
    · exact Matrix.PosSemidef.zero
    · exact hW b

/-- Coordinate projections on a labelled direct sum. -/
def coordinateProjection {N : Type*} [DecidableEq N] (b : N → Bool) : Matrix N N 𝕜 :=
  Matrix.diagonal (fun n => if b n then 1 else 0)

omit [Fintype Q] [DecidableEq Q] in
/-- These are literal self-adjoint idempotents. -/
theorem coordinateProjection_isProjection {N : Type*} [Fintype N] [DecidableEq N]
    (b : N → Bool) : IsStarProjection (coordinateProjection (𝕜 := 𝕜) b) := by
  constructor
  · change coordinateProjection b * coordinateProjection b = coordinateProjection b
    rw [coordinateProjection, Matrix.diagonal_mul_diagonal]
    congr 1
    ext n
    split_ifs <;> simp
  · change (coordinateProjection b).conjTranspose = coordinateProjection b
    ext i j
    by_cases hij : i = j
    · subst j
      cases b i <;> simp [coordinateProjection, Matrix.conjTranspose_apply]
    · simp [coordinateProjection, Matrix.conjTranspose_apply,
        hij, Ne.symm hij]

omit [Fintype Q] [DecidableEq Q] in
/-- Every two coordinate projections commute. -/
theorem coordinateProjection_commute {N : Type*} [Fintype N] [DecidableEq N]
    (a b : N → Bool) :
    Commute (coordinateProjection (𝕜 := 𝕜) a) (coordinateProjection b) := by
  exact Matrix.commute_diagonal _ _

omit [Fintype Q] in
/-- Positive binary weights produce a common projection dilation of dimension equal to
its sum of ranks. No positive-definiteness of the weights is required. -/
theorem compatible_has_dilation [Finite Q] {m : ℕ} (P : Fin m → Matrix Q Q 𝕜) (h : Compatible P) :
    ∃ r : (Fin m → Bool) → ℕ,
    ∃ E : Matrix (Σ b : Fin m → Bool, Fin (r b)) Q 𝕜,
    ∃ T : Fin m → Matrix (Σ b : Fin m → Bool, Fin (r b))
      (Σ b : Fin m → Bool, Fin (r b)) 𝕜,
      E.conjTranspose * E = 1 ∧ (∀ a, IsStarProjection (T a)) ∧
        (∀ a b, Commute (T a) (T b)) ∧ ∀ a, E.conjTranspose * T a * E = P a := by
  classical
  let _ := Fintype.ofFinite Q
  obtain ⟨W, hW, hw, hp⟩ := h
  choose r _ C hC using fun b => MinimumGramFactor.exists_minimum_factor (W b) (hW b)
  let E : Matrix (Σ b : Fin m → Bool, Fin (r b)) Q 𝕜 := fun p i => C p.1 p.2 i
  let T (a : Fin m) := coordinateProjection (𝕜 := 𝕜)
    (fun p : Σ b : Fin m → Bool, Fin (r b) => p.1 a)
  refine ⟨r, E, T, ?_, ?_, ?_, ?_⟩
  · have hg : E.conjTranspose * E = ∑ b, (C b).conjTranspose * C b := by
      ext i j
      change (∑ p : Σ b : Fin m → Bool, Fin (r b), star (E p i) * E p j) = _
      rw [Matrix.sum_apply, Fintype.sum_sigma]
      rfl
    rw [hg]
    simpa only [hC] using hw
  · intro a
    exact coordinateProjection_isProjection _
  · intro a b
    exact coordinateProjection_commute _ _
  · intro a
    rw [Matrix.mul_assoc]
    have hg : E.conjTranspose * (T a * E) = ∑ b, if b a then W b else 0 := by
      ext i j
      change (∑ p : Σ b : Fin m → Bool, Fin (r b),
        star (E p i) * (coordinateProjection (𝕜 := 𝕜)
          (fun p : Σ b : Fin m → Bool, Fin (r b) => p.1 a) * E) p j) = _
      simp only [coordinateProjection, Matrix.diagonal_mul, Fintype.sum_sigma,
        Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : b a = true
      · simp only [hb, ↓reduceIte, one_mul, E]
        exact congrFun (congrFun (hC b) i) j
      · simp [hb]
    exact hg.trans (hp a)

omit [Fintype Q] in
/-- A commuting projection dilation gives positive binary weights by compression of its atoms. -/
theorem dilation_compatible [Finite Q] {m : ℕ} {N : Type*} [Fintype N]
    (P : Fin m → Matrix Q Q 𝕜) (E : Matrix N Q 𝕜) (T : Fin m → Matrix N N 𝕜)
    (hE : E.conjTranspose * E = 1) (hT : ∀ a, IsStarProjection (T a))
    (hc : ∀ a b, Commute (T a) (T b))
    (hp : ∀ a, E.conjTranspose * T a * E = P a) : Compatible P := by
  classical
  let A := CommutingProjectionAtoms.atom T
  let W (b : Fin m → Bool) := E.conjTranspose * A b * E
  refine ⟨W, ?_, ?_, ?_⟩
  · intro b
    have ha := CommutingProjectionAtoms.atom_projection T hT hc b
    have hs : (A b).conjTranspose * A b = A b := by
      rw [show (A b).conjTranspose = A b from ha.isSelfAdjoint]
      exact ha.isIdempotentElem
    have hpos : (A b).PosSemidef := by
      rw [← hs]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    exact hpos.conjTranspose_mul_mul_same E
  · simp only [W, ← Matrix.sum_mul, ← Matrix.mul_sum, A,
      CommutingProjectionAtoms.sum_atoms, Matrix.mul_one, hE]
  · intro a
    have he : (∑ b, if b a then W b else 0) =
        E.conjTranspose * (∑ b, if b a then A b else 0) * E := by
      simp only [Matrix.sum_mul, Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      split_ifs <;> simp [W]
    rw [he, CommutingProjectionAtoms.atom_marginal]
    exact hp a

end

end WignerDilation.OperatorProofs.Support.PositiveDilation
