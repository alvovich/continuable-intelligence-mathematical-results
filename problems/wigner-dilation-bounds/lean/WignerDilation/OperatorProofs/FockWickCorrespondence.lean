import WignerDilation.OperatorProofs.FockReturnOrbit
import WignerDilation.OperatorProofs.FockVacuumSigns
import WignerDilation.OperatorProofs.FockStackParity
import WignerDilation.OperatorProofs.MaximalContourFin
import WignerDilation.OperatorProofs.ContourStackDecode
import WignerDilation.OperatorProofs.PencilWordLimit

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv
open scoped BigOperators

private theorem sum_indicator_eq_sum_subtype {D R : Type*} [Fintype D] [AddCommMonoid R]
    (P : D → Prop) [DecidablePred P] (z : R) :
    (∑ a : D, if P a then z else 0) = ∑ _a : {a // P a}, z := by
  rw [← Finset.sum_filter]
  rw [← Finset.sum_subtype_eq_sum_filter]
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext a
  simp

private theorem fockStackRun_eq_map_foldr {D I : Type*} [DecidableEq I]
    (f : D → WordStackOp I) (l : List D) (s : Option (List I)) :
    fockStackRun f l s = (l.map f).foldr (fun op state ↦ state.bind op.eval) s := by
  simp only [List.foldr_map, fockStackRun]

private theorem wick_involutive {D : Type*} {a : Perm D} (h : IsWickPair a) :
    Function.Involutive a := fun j ↦ by
  simpa only [pow_two, Perm.mul_apply, Perm.one_apply] using
    congrArg (fun t : Perm D ↦ t j) h.1

private theorem stackColor_signed {d m : ℕ} (c : Fin m → Fin d) (s : Fin m → Bool) (j : Fin m) :
    stackColor (signedFockStackOp c s j) = c j := by
  by_cases h : s j <;> simp [signedFockStackOp, h, stackColor]

/-- The free vacuum moments are exactly the Gaussian maximal colored Wick counts. -/
theorem fockWordVacuum_even_eq_maximalColoredWickCount {d m p : ℕ}
    (hm : m + 1 = 2 * p) (c : Fin (m + 1) → Fin d) :
    fockWordVacuum c = maximalColoredWickCount p c := by
  classical
  let D := Fin (m + 1)
  let L := List.finRange (m + 1)
  let P₀ := {a : Perm D // IsWickPair a}
  let P (a : P₀) := (∀ j, c (a.1 j) = c j) ∧
    Nat.card (RotationVertex (finRotate (m + 1) * a.1)) = p + 1
  let S (s : D → Bool) := fockStackRun (signedFockStackOp c s) L (some []) = some []
  let σ (a : P₀) (j : D) := decide (j < a.1 j)
  have hOp (a : P₀) (j : D) :
      signedFockStackOp c (σ a) j = contourAction a.1 c j := by
    by_cases h : j < a.1 j <;> simp [signedFockStackOp, contourAction, σ, h]
  let φ : {a // P a} → {s // S s} := fun a ↦ ⟨σ a.1, by
    change fockStackRun (signedFockStackOp c (σ a.1)) L (some []) = some []
    rw [fockStackRun_eq_map_foldr]
    rw [show signedFockStackOp c (σ a.val) = contourAction a.val.val c from funext (hOp a.val)]
    exact adjacentPairRemoval_eval (finRotate_adjacentPairRemoval_of_maximal_orbits
      a.val.val a.val.property hm a.property.2) (wick_involutive a.val.property)
        c a.property.1 (some [])⟩
  have hInj : Function.Injective φ := by
    intro a b hEq
    have hSigns (j : D) : σ a.val j = σ b.val j := congrFun (congrArg Subtype.val hEq) j
    have hOrient (j : D) : j < a.val.val j ↔ j < b.val.val j := by
      have hh := hSigns j
      unfold σ at hh
      exact decide_eq_decide.mp hh
    apply Subtype.ext
    apply Subtype.ext
    exact adjacentPairRemoval_pairing_injective a.val.val b.val.val L List.mem_finRange
      (finRotate_adjacentPairRemoval_of_maximal_orbits a.val.val a.val.property hm a.property.2)
      (finRotate_adjacentPairRemoval_of_maximal_orbits b.val.val b.val.property hm b.property.2)
      (wick_involutive a.val.property) (wick_involutive b.val.property) a.val.property.2 hOrient
  have hSurj : Function.Surjective φ := by
    intro s
    have hPos : 0 < p := by omega
    have hOrd : L.Pairwise (· < ·) := by
      change (List.finRange (m + 1)).Pairwise (· < ·)
      rw [List.finRange, List.pairwise_ofFn]
      exact fun _ _ h ↦ h
    have hLen : L.length = 2 * p := List.length_finRange.trans hm
    obtain ⟨a, ha, hColor, hAct, hCard⟩ := maximal_colored_pairing_of_returning_fockStack
      hPos (signedFockStackOp c s.val) L List.mem_finRange hOrd hLen s.property
    have hcc (j : D) : c (a j) = c j := by simpa only [stackColor_signed] using hColor j
    have hv : Nat.card (RotationVertex (finRotate (m + 1) * a)) = p + 1 := by
      simpa only [L, formPerm_finRange] using hCard
    let z : {a // P a} := ⟨⟨a, ha⟩, hcc, hv⟩
    refine ⟨z, Subtype.ext (funext fun j ↦ ?_)⟩
    have h := hAct j
    change contourAction a (fun i ↦ stackColor (signedFockStackOp c s.val i)) j =
      signedFockStackOp c s.val j at h
    simp only [stackColor_signed] at h
    change decide (j < a j) = s.val j
    by_cases hLt : j < a j <;> cases hS : s.val j <;>
      simp [hLt, hS, contourAction, signedFockStackOp] at h ⊢
  let e := Equiv.ofBijective φ ⟨hInj, hSurj⟩
  rw [fockWordVacuum_eq_sum_returning]
  unfold maximalColoredWickCount
  rw [sum_indicator_eq_sum_subtype, sum_indicator_eq_sum_subtype]
  exact (e.sum_comp (fun _ ↦ (1 : ℂ))).symm

/-- No odd colored semicircular word returns to the vacuum. -/
theorem fockWordVacuum_odd_eq_zero {d m : ℕ} (hm : Odd m) (c : Fin m → Fin d) :
    fockWordVacuum c = 0 := by
  classical
  rw [fockWordVacuum_eq_sum_returning]
  apply Finset.sum_eq_zero
  intro s _
  apply if_neg
  intro h
  have he := even_length_of_returning_stackRun (signedFockStackOp c s) (List.finRange m) h
  rw [List.length_finRange] at he
  exact (Nat.not_even_iff_odd.mpr hm) he

end WignerDilation.OperatorProofs
