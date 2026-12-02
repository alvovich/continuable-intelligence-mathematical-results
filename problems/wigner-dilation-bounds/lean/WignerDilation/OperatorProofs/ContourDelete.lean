import Mathlib.GroupTheory.Perm.Cycle.Basic

namespace WignerDilation.OperatorProofs

open Equiv

variable {D : Type*} [DecidableEq D]

/-- Cutting a dart from its cycle fixes that dart and connects its predecessor to its successor. -/
def skipDart (sigma : Perm D) (x : D) : Perm D := swap x (sigma x) * sigma

theorem skipDart_fixed (sigma : Perm D) (x : D) : skipDart sigma x x = x := by
  simp [skipDart, Perm.mul_apply]

theorem skipDart_of_image_ne (sigma : Perm D) (x z : D) (hz : z ≠ x) (h : sigma z ≠ x) :
    skipDart sigma x z = sigma z := by
  rw [skipDart, Perm.mul_apply, swap_apply_of_ne_of_ne h (sigma.injective.ne hz)]

theorem skipDart_predecessor (sigma : Perm D) (x z : D) (h : sigma z = x) :
    skipDart sigma x z = sigma x := by
  simp [skipDart, Perm.mul_apply, h]

theorem skipDart_preserves_fixed (sigma : Perm D) (x z : D) (h : sigma z = z) :
    skipDart sigma x z = z := by
  by_cases hz : z = x
  · subst z
    exact skipDart_fixed sigma x
  · rw [skipDart_of_image_ne _ _ _ hz (by rwa [h]) , h]

/-- Retaining the cyclic orders on undeleted darts and fixing each deleted dart. -/
def cutDarts (sigma : Perm D) (removed : List D) : Perm D := removed.foldl skipDart sigma

theorem cutDarts_retains_arc (sigma : Perm D) (removed : List D) {x : D}
    (hx : x ∉ removed) (hy : sigma x ∉ removed) :
    cutDarts sigma removed x = sigma x := by
  induction removed generalizing sigma with
  | nil => rfl
  | cons a rest ih =>
    have hx' := not_or.mp (fun h ↦ hx (List.mem_cons.mpr h))
    have hy' := not_or.mp (fun h ↦ hy (List.mem_cons.mpr h))
    have eq := skipDart_of_image_ne sigma a x hx'.1 hy'.1
    unfold cutDarts
    rw [List.foldl_cons]
    change cutDarts (skipDart sigma a) rest x = sigma x
    rw [ih (skipDart sigma a) hx'.2 (by rw [eq]; exact hy'.2), eq]

private theorem cutDarts_preserves_fixed (sigma : Perm D) (removed : List D) (x : D)
    (hx : sigma x = x) : cutDarts sigma removed x = x := by
  induction removed generalizing sigma with
  | nil => exact hx
  | cons a rest ih =>
    exact ih (skipDart sigma a) (skipDart_preserves_fixed sigma a x hx)

theorem cutDarts_deleted_fixed (sigma : Perm D) (removed : List D) {x : D} (hx : x ∈ removed) :
    cutDarts sigma removed x = x := by
  induction removed generalizing sigma with
  | nil => simp at hx
  | cons a rest ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact cutDarts_preserves_fixed (skipDart sigma x) rest x (skipDart_fixed sigma x)
    · exact ih (skipDart sigma a) hx

/-- Each surviving consecutive pair remains consecutive after cutting the other darts. -/
theorem cutDarts_contour_retains_arc (sigma pairing : Perm D) (removed : List D) {x : D}
    (hx : pairing x ∉ removed) (hy : (sigma * pairing) x ∉ removed) :
    (cutDarts sigma removed * pairing) x = (sigma * pairing) x := by
  simpa only [Perm.mul_apply] using cutDarts_retains_arc sigma removed hx hy

end WignerDilation.OperatorProofs
