import WignerDilation.OperatorProofs.RetainedContour

namespace WignerDilation.OperatorProofs

open Equiv

variable {D : Type*} [Fintype D] [DecidableEq D]

open Classical in
/-- The tree contour has at most one changed successor for each deleted original dart. -/
theorem card_retained_face_overrides_le (a gamma : Perm D) (S : Finset D)
    (hw : IsWickPair a) (ha : ∀ x, x ∈ S ↔ a x ∈ S) :
    (Finset.univ.filter (fun x : {x : D // x ∈ S} ↦
      ((retainedRotation (gamma * a) S * retainedPairing a S ha) x).val ≠
        (retainedRotation gamma S x).val)).card ≤ Sᶜ.card := by
  classical
  apply Finset.card_le_card_of_injOn (fun x : {x : D // x ∈ S} ↦ gamma x.val)
  · intro x hx
    apply Finset.mem_compl.mpr
    intro hγ
    have hbase : (retainedRotation gamma S x).val = gamma x.val := by
      change cutDarts gamma Sᶜ.toList x.val = gamma x.val
      apply cutDarts_retains_arc
      · simp [x.prop]
      · simp [hγ]
    exact (Finset.mem_filter.mp hx).2 ((retained_face_preserves_arc a gamma S hw ha x hγ).trans
      hbase.symm)
  · intro x _ y _ h
    exact Subtype.ext (gamma.injective h)

end WignerDilation.OperatorProofs
