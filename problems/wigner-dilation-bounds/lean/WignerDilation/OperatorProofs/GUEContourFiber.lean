import WignerDilation.OperatorProofs.GUEColoredContour
import WignerDilation.OperatorProofs.RetainedWickChart
import WignerDilation.OperatorProofs.IntactContourBlocks
import WignerDilation.OperatorProofs.ContourPatternCount
import WignerDilation.OperatorProofs.ContourFiberCounts

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv

variable {p d : ℕ}

local notation "D" => Fin (2 * p)

noncomputable def keptGUEFaceOn (hp : 0 < p) (X : ColoredGUEWick p d)
    (S : Finset D) (hS : coloredGUEWickRetained hp X = S) : Perm ↥S :=
  hS ▸ coloredGUEWickFace hp X

noncomputable def keptGUEPairingOn (hp : 0 < p) (X : ColoredGUEWick p d)
    (S : Finset D) (hS : coloredGUEWickRetained hp X = S) : Perm ↥S :=
  hS ▸ coloredGUEWickRetainedPairing hp X

theorem keptGUEPairingOn_apply (hp : 0 < p) (X : ColoredGUEWick p d)
    (S : Finset D) (hS : coloredGUEWickRetained hp X = S) (x : ↥S) :
    (keptGUEPairingOn hp X S hS x).val = X.val.1 x.val := by
  subst S
  rfl

private theorem keptGUEPairingOn_isWickPair (hp : 0 < p) (X : ColoredGUEWick p d)
    (S : Finset D) (hS : coloredGUEWickRetained hp X = S) :
    IsWickPair (keptGUEPairingOn hp X S hS) := by
  subst S
  exact retainedPairing_isWickPair _ _ (mem_coloredGUEWickRetained_iff hp X) X.prop.1

private theorem keptGUEFaceOn_sameCycle (hp : 0 < p) (X : ColoredGUEWick p d)
    (S : Finset D) (hS : coloredGUEWickRetained hp X = S) (x y : ↥S) :
    (keptGUEFaceOn hp X S hS).SameCycle x y := by
  subst S
  let : Nontrivial (RotationVertex (coloredGUEWickRotation X)) :=
    nontrivial_coloredGUEWickRotation_of_retained_nonempty hp X ⟨x.val, x.prop⟩
  exact retainedRibbonDarts_face_sameCycle X.prop.1 (coloredGUEWickTree hp X).val
    (coloredGUEWickTree hp X).prop.1 (coloredGUEWickTree hp X).prop.2 x y

private theorem keptGUEFaceOn_retains_arc (hp : 0 < p) (X : ColoredGUEWick p d)
    (S : Finset D) (hS : coloredGUEWickRetained hp X = S) (x : ↥S)
    (hx : finRotate (2 * p) x.val ∈ S) :
    (keptGUEFaceOn hp X S hS x).val = finRotate (2 * p) x.val := by
  subst S
  exact retained_face_preserves_arc X.val.1 (finRotate (2 * p)) _ X.prop.1
    (mem_coloredGUEWickRetained_iff hp X) x hx

open Classical in
theorem keptGUEFaceOn_card_changes (hp : 0 < p) (X : ColoredGUEWick p d)
    (S : Finset D) (hS : coloredGUEWickRetained hp X = S) :
    Fintype.card {x : ↥S // keptGUEFaceOn hp X S hS x ≠
      retainedRotation (finRotate (2 * p)) S x} ≤ Sᶜ.card := by
  subst S
  exact card_coloredGUEWickFace_changes hp X

private theorem keptGUEPairingOn_contour (hp : 0 < p) (X : ColoredGUEWick p d)
    (S : Finset D) (hS : coloredGUEWickRetained hp X = S) {n : ℕ} [NeZero n]
    (e : Fin n ≃ ↥S) (hchart : ∀ i, e (finRotate n i) = keptGUEFaceOn hp X S hS (e i)) :
    AdjacentPairRemoval (e.symm.permCongr (keptGUEPairingOn hp X S hS)) (List.finRange n) := by
  subst S
  let : Nontrivial (RotationVertex (coloredGUEWickRotation X)) :=
    nontrivial_coloredGUEWickRotation_of_retained_nonempty hp X ⟨(e 0).val, (e 0).prop⟩
  exact retainedWickChart_adjacentPairRemoval X.prop.1 (coloredGUEWickTree hp X).val
    (coloredGUEWickTree hp X).prop.1 (coloredGUEWickTree hp X).prop.2 e hchart

private theorem equal_of_removed_and_kept (U V : ColoredGUEWick p d) (S : Finset D)
    (hr : ∀ x ∉ S, U.val.1 x = V.val.1 x ∧ doubledColor U.val.2 x = doubledColor V.val.2 x)
    (hk : ∀ x ∈ S, U.val.1 x = V.val.1 x ∧ doubledColor U.val.2 x = doubledColor V.val.2 x) :
    U = V := by
  have h (x : D) : U.val.1 x = V.val.1 x ∧
      doubledColor U.val.2 x = doubledColor V.val.2 x := by
    by_cases hS : x ∈ S
    · exact hk x hS
    · exact hr x hS
  exact Subtype.ext (Prod.ext (Perm.ext fun x ↦ (h x).1)
    (doubledColor_injective (funext fun x ↦ (h x).2)))

abbrev FixedGUEContour (hp : 0 < p) (S : Finset D) (F : ↥S → ↥S) :=
  {X : ColoredGUEWick p d // ∃ hS : coloredGUEWickRetained hp X = S,
    (keptGUEFaceOn hp X S hS : ↥S → ↥S) = F}

open Classical in
/-- Fixing the original deletion set and sparse successor leaves only removed dart data
and a sharp Fock-bounded choice of colored contour pairing. -/
theorem realCard_fixedGUEContour_le (hp : 0 < p) [Nonempty (Fin d)]
    (S : Finset D) (F : ↥S → ↥S) :
    (Nat.card (FixedGUEContour (d := d) hp S F) : ℝ) ≤
      ((2 * p : ℕ) : ℝ) ^ Sᶜ.card * (d : ℝ) ^ Sᶜ.card *
        ((1 + Real.sqrt d) ^ S.card * (2 : ℝ) ^ Sᶜ.card) := by
  classical
  let Y := FixedGUEContour (d := d) hp S F
  let R := ↥(Sᶜ)
  let A := (R → D) × (R → Fin d)
  let deleted (y : Y) : A := (fun x ↦ y.val.val.1 x.val, fun x ↦ doubledColor y.val.val.2 x.val)
  have hA : (Nat.card A : ℝ) = ((2 * p : ℕ) : ℝ) ^ Sᶜ.card * (d : ℝ) ^ Sᶜ.card := by
    simp only [A, R, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe, Nat.cast_mul, Nat.cast_pow]
  have hdeleted {u v : Y} (h : deleted u = deleted v) (x : D) (hx : x ∉ S) :
      u.val.val.1 x = v.val.val.1 x ∧ doubledColor u.val.val.2 x = doubledColor v.val.val.2 x := by
    let y : R := ⟨x, Finset.mem_compl.mpr hx⟩
    exact ⟨congrFun (congrArg Prod.fst h) y, congrFun (congrArg Prod.snd h) y⟩
  by_cases hY : Nonempty Y
  · let y₀ := Classical.choice hY
    by_cases hS' : S.Nonempty
    · let root : ↥S := ⟨S.min' hS', S.min'_mem hS'⟩
      let f := keptGUEFaceOn hp y₀.val S y₀.prop.choose
      have hcycl (x : ↥S) : f.SameCycle root x :=
        keptGUEFaceOn_sameCycle hp y₀.val S y₀.prop.choose root x
      let n := orderOf f
      let e := cycleChart f root hcycl
      let : NeZero n := ⟨ne_of_gt (orderOf_pos f)⟩
      have hn : n = S.card :=
        (orderOf_eq_card_of_single_cycle f root hcycl).trans (Fintype.card_coe S)
      have hchart (i : Fin n) : e (finRotate n i) = f (e i) := cycleChart_succ f root hcycl i
      have hroot : e 0 = root := by simp [e, cycleChart_apply]
      have hmin (x : ↥S) : (e 0).val ≤ x.val := hroot ▸ S.min'_le _ x.prop
      obtain ⟨blocks, hflat, hcount, hcol⟩ := exists_rooted_contour_pattern e f hchart hmin
        (keptGUEFaceOn_retains_arc hp y₀.val S y₀.prop.choose)
      have hall (i : Fin n) : i ∈ blocks.flatMap ContourBlock.darts := by
        rw [hflat]
        exact List.mem_finRange i
      let B := {b : Perm (Fin n) × (Fin n → Fin d) // CompatibleContourPair blocks b}
      let extract (y : Y) : Perm (Fin n) × (Fin n → Fin d) :=
        (e.symm.permCongr (keptGUEPairingOn hp y.val S y.prop.choose),
          fun i ↦ doubledColor y.val.val.2 (e i).val)
      have hcompat (y : Y) : CompatibleContourPair blocks (extract y) := by
        refine ⟨isWickPair_permCongr _ _ (keptGUEPairingOn_isWickPair hp y.val S y.prop.choose),
          ?_, ?_, hcol y.val.val.2⟩
        · rw [hflat]
          apply keptGUEPairingOn_contour hp y.val S y.prop.choose e
          intro i
          rw [hchart]
          exact congrFun (y₀.prop.choose_spec.trans y.prop.choose_spec.symm) (e i)
        · intro i
          change doubledColor y.val.val.2
            (e (e.symm.permCongr (keptGUEPairingOn hp y.val S y.prop.choose) i)).val =
              doubledColor y.val.val.2 (e i).val
          rw [permCongr_apply, symm_symm, e.apply_symm_apply, keptGUEPairingOn_apply]
          exact y.val.prop.2 (e i).val
      let code (y : Y) : A × B := (deleted y, ⟨extract y, hcompat y⟩)
      have hinj : Function.Injective code := by
        intro u v hu
        apply Subtype.ext
        apply equal_of_removed_and_kept u.val v.val S (hdeleted (congrArg Prod.fst hu))
        intro x hx
        obtain ⟨i, hi⟩ := e.surjective ⟨x,hx⟩
        have hkeep : extract u = extract v := congrArg (fun z ↦ z.2.val) hu
        have hpair := e.symm.permCongr.injective (congrArg Prod.fst hkeep)
        have hval := congrArg (fun b : Perm ↥S ↦ (b ⟨x,hx⟩).val) hpair
        rw [keptGUEPairingOn_apply, keptGUEPairingOn_apply] at hval
        have hc := congrFun (congrArg Prod.snd hkeep) i
        change doubledColor u.val.val.2 (e i).val = doubledColor v.val.val.2 (e i).val at hc
        rw [hi] at hc
        exact ⟨hval, hc⟩
      have hcnt : (Nat.card Y : ℝ) ≤ (Nat.card (A × B) : ℝ) :=
        Nat.cast_le.mpr (Nat.card_le_card_of_injective code hinj)
      have hb := realCard_compatibleContourPairs_le (ι := Fin d) blocks hall Sᶜ.card hcount
      rw [hflat, List.length_finRange, Fintype.card_fin] at hb
      have hb' := hb.trans_eq (congrArg
        (fun k ↦ (1 + Real.sqrt d) ^ k * (2 : ℝ) ^ Sᶜ.card) hn)
      rw [Nat.card_prod, Nat.cast_mul, hA] at hcnt
      exact hcnt.trans (mul_le_mul_of_nonneg_left hb' (by positivity))
    · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS'
      have hinj : Function.Injective deleted := by
        intro u v he
        apply Subtype.ext
        apply equal_of_removed_and_kept u.val v.val S (hdeleted he)
        intro x hx
        rw [hempty] at hx
        exact (Finset.notMem_empty x hx).elim
      have hcnt : (Nat.card Y : ℝ) ≤ (Nat.card A : ℝ) :=
        Nat.cast_le.mpr (Nat.card_le_card_of_injective deleted hinj)
      rw [hA] at hcnt
      refine hcnt.trans (le_mul_of_one_le_right (by positivity) ?_)
      rw [hempty, Finset.card_empty, pow_zero, one_mul]
      exact one_le_pow₀ (by norm_num)
  · let : IsEmpty Y := not_nonempty_iff.mp hY
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    positivity

end WignerDilation.OperatorProofs
