import WignerDilation.OperatorProofs.PeelPairExtension
import WignerDilation.OperatorProofs.ContourListTransport
import WignerDilation.OperatorProofs.ContourConjugation
import WignerDilation.OperatorProofs.CyclicListCut

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv

variable {D : Type*} [DecidableEq D] {x y : D}

theorem formPerm_append_pair (before after : List D) (x y : D)
    (h : (before ++ x :: y :: after).Nodup) :
    (before ++ x :: y :: after).formPerm x = y := by
  have hEq := List.formPerm_rotate (before ++ x :: y :: after) h before.length
  rw [List.rotate_append_length_eq before (x :: y :: after)] at hEq
  rw [← hEq]
  exact List.formPerm_apply_head x y (after ++ before) (List.nodup_append_comm.mp h)

/-- The adjacent arc adds exactly one rotation orbit when restoring the full face. -/
theorem card_rotationOrbit_extendWickPair [Finite D]
    (before after : List D)
    (hL : (before ++ x :: y :: after).Nodup)
    (hxy : x ≠ y)
    (hNext : (before ++ x :: y :: after).formPerm y ≠ x)
    (a : Perm {z : D // z ≠ x ∧ z ≠ y})
    (ha : IsWickPair a)
    (rest : List {z : D // z ≠ x ∧ z ≠ y})
    (hMap : rest.map Subtype.val = before ++ after)
    (hAll : ∀ z, z ∈ rest) :
    Nat.card (PairOrbit ((before ++ x :: y :: after).formPerm * extendWickPair x y a)) =
      Nat.card (PairOrbit (rest.formPerm * a)) + 1 := by
  let : Fintype D := Fintype.ofFinite D
  let L := before ++ x :: y :: after
  let γ := L.formPerm
  let b := extendWickPair x y a
  have hb : IsWickPair b := extendWickPair_isWickPair hxy ha
  have hE : b x = γ x := (extendWickPair_apply_left a).trans
    (formPerm_append_pair before after x y hL).symm
  have hNext' : γ (b x) ≠ x := by
    simpa only [b, extendWickPair_apply_left] using hNext
  let e := extendWickPair_complementEquiv a
  have hB : e.permCongr a = peelPairing b hb x := by
    apply Perm.ext
    intro z
    obtain ⟨u, rfl⟩ := e.surjective z
    apply Subtype.ext
    change (a u).val = b u.val
    exact (extendWickPair_apply_subtype a u).symm
  have hCut : cutDarts γ [x, b x] = (before ++ after).formPerm := by
    rw [show b x = y from extendWickPair_apply_left a]
    exact cutDarts_formPerm_append_pair before after x y hL
  have hRest : rest.Nodup := by
    apply List.Nodup.of_map (f := Subtype.val)
    rw [hMap]
    exact hL.sublist (((List.sublist_cons_self y after).cons x).append_left before)
  have hP : e.permCongr rest.formPerm = peelRotation γ b x := by
    apply Perm.ext
    intro z
    obtain ⟨u, rfl⟩ := e.surjective z
    apply Subtype.ext
    change (rest.formPerm u).val = cutDarts γ [x, b x] u.val
    have h := formPerm_map_of_mem Subtype.val_injective hRest (hAll u)
    rw [hMap, ← hCut] at h
    exact h.symm
  have hA := card_peelRotation_orbits_add_one hb x hE hNext'
  have hPeel : peelRotation (γ * b) b x = e.permCongr (rest.formPerm * a) := by
    have hPairSq : (peelPairing b hb x)^2 = 1 := (peelPairing_isWickPair hb x).1
    have hFace := peelRotation_face hb x hE hNext'
    rw [permCongr_mul, hP, hB, hFace, mul_assoc, ← pow_two, hPairSq, mul_one]
  rw [hPeel, Nat.card_congr (rotationVertex_permCongr e (rest.formPerm * a)).symm] at hA
  exact hA.symm

end WignerDilation.OperatorProofs
