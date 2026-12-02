import WignerDilation.OperatorProofs.ContourLeaf
import WignerDilation.OperatorProofs.RetainedContour

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv

variable {D : Type*} [DecidableEq D] {a gamma : Perm D}

omit [DecidableEq D] in
private theorem wick_involutive (ha : IsWickPair a) (x : D) : a (a x) = x := by
  simpa only [pow_two, Perm.mul_apply, Perm.one_apply] using
    congrArg (fun f : Perm D ↦ f x) ha.1

variable [Fintype D]

/-- The remaining darts after peeling one adjacent Wick pair. -/
def peelDarts (a : Perm D) (x : D) : Finset D := {z ∈ Finset.univ | z ≠ x ∧ z ≠ a x}

omit [Fintype D] [DecidableEq D] in
private theorem sameCycle_of_fixed (p : Perm D) {x y : D} (hx : p x = x)
    (hy : p.SameCycle x y) : x = y := by
  obtain ⟨n, hn⟩ := hy
  exact (Perm.zpow_apply_eq_self_of_apply_eq_self hx n).symm.trans hn

private theorem mem_peelDarts (z x : D) : z ∈ peelDarts a x ↔ z ≠ x ∧ z ≠ a x := by
  simp [peelDarts]

private theorem peelDarts_partner (ha : IsWickPair a) (x z : D) :
    z ∈ peelDarts a x ↔ a z ∈ peelDarts a x := by
  simp only [mem_peelDarts]
  have hz : a z = x ↔ z = a x := by
    rw [← a.injective.eq_iff, wick_involutive ha z]
  simp only [ne_eq, hz, a.injective.eq_iff, and_comm]

private theorem orderedCut_mem (p : Perm D) (x z : D) :
    cutDarts p [x, a x] z ∈ peelDarts a x ↔ z ∈ peelDarts a x := by
  apply perm_mem_of_fixes_outside
  intro w hw
  apply cutDarts_deleted_fixed
  simp only [mem_peelDarts, not_and_or, not_not] at hw
  simpa using hw

/-- Cut a specific pair in the indicated order and restrict to the survivors. -/
def peelRotation (p a : Perm D) (x : D) : Perm ↥(peelDarts a x) :=
  (cutDarts p [x, a x]).subtypePerm (orderedCut_mem p x)

theorem peelRotation_sameCycle (p a : Perm D) (x : D) (y z : ↥(peelDarts a x)) :
    (peelRotation p a x).SameCycle y z ↔ p.SameCycle y.val z.val := by
  unfold peelRotation
  rw [sameCycle_subtypePerm_iff]
  apply cutDarts_sameCycle_iff
  · simpa using (mem_peelDarts y.val x (a := a)).mp y.prop
  · simpa using (mem_peelDarts z.val x (a := a)).mp z.prop

/-- The pairing remains a fixed-point-free involution after peeling. -/
def peelPairing (a : Perm D) (ha : IsWickPair a) (x : D) : Perm ↥(peelDarts a x) :=
  retainedPairing a _ (peelDarts_partner ha x)

theorem peelPairing_isWickPair (ha : IsWickPair a) (x : D) :
    IsWickPair (peelPairing a ha x) :=
  retainedPairing_isWickPair _ _ _ ha

/-- The surviving face rotates through the old order with the adjacent pair removed. -/
theorem peelRotation_face (ha : IsWickPair a) (x : D) (hxy : a x = gamma x)
    (hn : gamma (a x) ≠ x) :
    peelRotation gamma a x = peelRotation (gamma * a) a x * peelPairing a ha x := by
  apply Perm.ext
  intro z
  apply Subtype.ext
  have hz := (mem_peelDarts z.val x).mp z.prop
  exact (cut_adjacent_pair_face a gamma ha x hxy hn hz.1 hz.2).symm

private theorem pairOrbit_peelRotation_equiv (ha : IsWickPair a) (x : D)
    (hxy : a x = gamma x) (hn : gamma (a x) ≠ x) :
    Nonempty (PairOrbit (peelRotation (gamma * a) a x) ≃
      {q : PairOrbit (gamma * a) // q ≠ pairOrbit (gamma * a) (a x)}) := by
  let σ := gamma * a
  let B := peelRotation σ a x
  have hf : σ (a x) = a x := by
    change gamma (a (a x)) = a x
    rw [wick_involutive ha, ← hxy]
  have hneq (z : ↥(peelDarts a x)) : pairOrbit σ z.val ≠ pairOrbit σ (a x) := by
    intro h
    have hh : σ.SameCycle (a x) z.val := Quotient.exact h.symm
    exact ((mem_peelDarts z.val x).mp z.prop).2 (sameCycle_of_fixed σ hf hh).symm
  let f : ↥(peelDarts a x) → {q : PairOrbit σ // q ≠ pairOrbit σ (a x)} :=
    fun z ↦ ⟨pairOrbit σ z.val, hneq z⟩
  have hrel (u w : ↥(peelDarts a x)) : B.SameCycle u w ↔ f u = f w := by
    rw [peelRotation_sameCycle]
    exact ⟨fun h ↦ Subtype.ext (Quotient.sound h),
      fun h ↦ Quotient.exact (congrArg Subtype.val h)⟩
  let F : PairOrbit B → {q : PairOrbit σ // q ≠ pairOrbit σ (a x)} :=
    Quotient.lift f (fun u w h ↦ (hrel u w).mp h)
  refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩⟩
  · intro u w h
    induction u using Quotient.inductionOn
    induction w using Quotient.inductionOn
    exact Quotient.sound ((hrel _ _).mpr h)
  · rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn
    rename_i z
    have hzy : z ≠ a x := fun e ↦ hq (congrArg (pairOrbit σ) e)
    by_cases hzx : z = x
    · subst z
      have hσx : σ x ≠ x := hn
      have hσy : σ x ≠ a x := fun e ↦ ha.2 x (σ.injective (e.trans hf.symm)).symm
      let w : ↥(peelDarts a x) := ⟨σ x, (mem_peelDarts _ _).mpr ⟨hσx,hσy⟩⟩
      refine ⟨pairOrbit B w, Subtype.ext ?_⟩
      have hstep : σ.SameCycle (σ x) x := (show σ.SameCycle x (σ x) from ⟨1, by simp⟩).symm
      exact Quotient.sound hstep
    · let w : ↥(peelDarts a x) := ⟨z, (mem_peelDarts _ _).mpr ⟨hzx,hzy⟩⟩
      exact ⟨pairOrbit B w, rfl⟩

/-- Peeling a consecutive pair removes exactly one vertex from its ribbon map. -/
theorem card_peelRotation_orbits_add_one (ha : IsWickPair a) (x : D) (hxy : a x = gamma x)
    (hn : gamma (a x) ≠ x) :
    Nat.card (PairOrbit (peelRotation (gamma * a) a x)) + 1 =
      Nat.card (PairOrbit (gamma * a)) := by
  classical
  let : Fintype (PairOrbit (gamma * a)) := Fintype.ofFinite _
  obtain ⟨e⟩ := pairOrbit_peelRotation_equiv ha x hxy hn
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]
  have : Nonempty (PairOrbit (gamma * a)) := ⟨pairOrbit _ x⟩
  have hp : 0 < Fintype.card (PairOrbit (gamma * a)) := Fintype.card_pos
  omega

end WignerDilation.OperatorProofs
