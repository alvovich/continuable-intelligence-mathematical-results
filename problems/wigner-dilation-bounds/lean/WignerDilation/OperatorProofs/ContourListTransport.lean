import WignerDilation.OperatorProofs.ContourStackRuns
import Mathlib.GroupTheory.Perm.List

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv

variable {D E : Type*} [LinearOrder D] [LinearOrder E]

/-- A leaf-removal proof transports along an order-preserving map intertwining both pairings. -/
theorem AdjacentPairRemoval.map_of_intertwine {a : Perm D} {b : Perm E} {l : List D}
    (h : AdjacentPairRemoval a l) (f : D → E) (hf : StrictMono f)
    (hab : ∀ x, f (a x) = b (f x)) : AdjacentPairRemoval b (l.map f) := by
  induction h with
  | nil => exact .nil
  | @insert before after x hx h ih =>
    simp only [List.map_append, List.map_cons, hab] at ih ⊢
    exact .insert (by simpa only [← hab] using hf hx) ih
  | @wrap inner x hx h ih =>
    simp only [List.map_cons, List.map_append, List.map_nil, hab]
    exact .wrap (by simpa only [← hab] using hf hx) ih

omit [LinearOrder D] [LinearOrder E] in
/-- A cyclic successor depends only on position along the list, so embeddings commute with it. -/
theorem formPerm_map_of_mem [DecidableEq D] [DecidableEq E] {l : List D}
    {f : D → E} (hf : Function.Injective f) (h : l.Nodup) {x : D} (hx : x ∈ l) :
    (l.map f).formPerm (f x) = f (l.formPerm x) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < (l.map f).length := by simpa using hi
  have hget : (l.map f)[i] = f l[i] := List.getElem_map ..
  rw [← hget, List.formPerm_apply_getElem _ (h.map hf), List.formPerm_apply_getElem _ h]
  simp only [List.length_map, List.getElem_map]

end WignerDilation.OperatorProofs
