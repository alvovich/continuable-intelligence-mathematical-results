import WignerDilation.OperatorProofs.ContourTreeSize
import WignerDilation.OperatorProofs.ContourCycles

namespace WignerDilation.OperatorProofs

open Equiv

variable {D : Type*} [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
theorem perm_mem_of_fixes_outside (p : Perm D) (S : Finset D)
    (h : ∀ x ∉ S, p x = x) (x : D) :
    p x ∈ S ↔ x ∈ S := by
  constructor
  · intro hx
    by_contra hn
    exact hn (h x hn ▸ hx)
  · intro hx
    by_contra hn
    exact hn (p.injective (h (p x) hn).symm ▸ hx)

private theorem cutDarts_mem (sigma : Perm D) (S : Finset D) (x : D) :
    cutDarts sigma Sᶜ.toList x ∈ S ↔ x ∈ S := by
  apply perm_mem_of_fixes_outside
  intro y hy
  exact cutDarts_deleted_fixed sigma _ (Finset.mem_toList.mpr (Finset.mem_compl.mpr hy))

/-- Restrict the cut vertex rotation to the surviving darts. -/
noncomputable def retainedRotation (sigma : Perm D) (S : Finset D) : Perm {x : D // x ∈ S} :=
  (cutDarts sigma Sᶜ.toList).subtypePerm (cutDarts_mem sigma S)

omit [Fintype D] [DecidableEq D] in
theorem sameCycle_subtypePerm_iff {p : Perm D} {S : Finset D}
    (h : ∀ x, p x ∈ S ↔ x ∈ S) (x y : {x : D // x ∈ S}) :
    (p.subtypePerm h).SameCycle x y ↔ p.SameCycle x.1 y.1 := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hh := congrArg Subtype.val hk
    rwa [Perm.subtypePerm_apply_zpow_of_mem] at hh
  · rintro ⟨k, hk⟩
    refine ⟨k, Subtype.ext ?_⟩
    rwa [Perm.subtypePerm_apply_zpow_of_mem]

/-- Restricting rotations after removing darts preserves the original vertex labels. -/
theorem retainedRotation_sameCycle (sigma : Perm D) (S : Finset D)
    (x y : {x : D // x ∈ S}) :
    (retainedRotation sigma S).SameCycle x y ↔
      rotationVertex sigma x.1 = rotationVertex sigma y.1 := by
  unfold retainedRotation
  rw [sameCycle_subtypePerm_iff]
  have hx : x.1 ∉ Sᶜ.toList := by simp [x.prop]
  have hy : y.1 ∉ Sᶜ.toList := by simp [y.prop]
  rw [cutDarts_sameCycle_iff _ _ hx hy]
  exact ⟨@Quotient.sound _ (Perm.SameCycle.setoid sigma) _ _,
    @Quotient.exact _ (Perm.SameCycle.setoid sigma) _ _⟩

/-- The original pairing stays a permutation of the retained dart subtype. -/
def retainedPairing (a : Perm D) (S : Finset D) (ha : ∀ x, x ∈ S ↔ a x ∈ S) :
    Perm {x : D // x ∈ S} :=
  a.subtypePerm (fun x ↦ (ha x).symm)

omit [Fintype D] [DecidableEq D] in
theorem retainedPairing_isWickPair (a : Perm D) (S : Finset D)
    (ha : ∀ x, x ∈ S ↔ a x ∈ S) (hw : IsWickPair a) :
    IsWickPair (retainedPairing a S ha) := by
  constructor
  · ext x
    simp only [pow_two, Perm.mul_apply, Perm.one_apply]
    change a (a x.val) = x.val
    simpa only [pow_two, Perm.mul_apply, Perm.one_apply] using
      congrArg (fun f : Perm D ↦ f x.val) hw.1
  · intro x hx
    exact hw.2 x.val (congrArg Subtype.val hx)

/-- The face after contraction still follows every retained original consecutive edge. -/
theorem retained_face_preserves_arc (a gamma : Perm D) (S : Finset D)
    (hw : IsWickPair a) (ha : ∀ x, x ∈ S ↔ a x ∈ S) (x : {x : D // x ∈ S})
    (hγ : gamma x.val ∈ S) :
    ((retainedRotation (gamma * a) S * retainedPairing a S ha) x).val = gamma x.val := by
  have hi : a (a x.val) = x.val := by
    simpa only [pow_two, Perm.mul_apply, Perm.one_apply] using
      congrArg (fun f : Perm D ↦ f x.val) hw.1
  change cutDarts (gamma * a) Sᶜ.toList (a x.val) = gamma x.val
  rw [cutDarts_retains_arc]
  · simp only [Perm.mul_apply, hi]
  · simp [(ha x.val).mp x.prop]
  · simp [Perm.mul_apply, hi, hγ]

end WignerDilation.OperatorProofs
