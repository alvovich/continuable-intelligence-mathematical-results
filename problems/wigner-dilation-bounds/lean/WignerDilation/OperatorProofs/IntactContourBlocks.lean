import WignerDilation.OperatorProofs.AdjacentColorPairs
import WignerDilation.OperatorProofs.ContourConjugation
import WignerDilation.OperatorProofs.ContourListTransport
import WignerDilation.OperatorProofs.ContourPatternExtract
import WignerDilation.OperatorProofs.CyclicListCut

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv

variable {p n : ℕ}

/-- In the least-dart chart, every surviving original adjacent pair gives an intact line block. -/
theorem original_mateAdjacency {S : Finset (Fin (2 * p))} [NeZero n]
    (e : Fin n ≃ ↥S) (f : Perm ↥S)
    (hchart : ∀ i, e (finRotate n i) = f (e i))
    (hmin : ∀ x : ↥S, (e 0).val ≤ x.val)
    (hstep : ∀ x : ↥S, finRotate (2 * p) x.val ∈ S →
      (f x).val = finRotate (2 * p) x.val) :
    MateAdjacency (adjacentMate p) ((List.finRange n).map (fun i ↦ (e i).val)) := by
  let l := (List.finRange n).map (fun i ↦ (e i).val)
  have hN : l.Nodup := (List.nodup_finRange _).map (Subtype.val_injective.comp e.injective)
  have hintact (x : Fin (2 * p)) (hx : x ∈ l) (hm : adjacentMate p x ∈ l)
      (heven : x.val % 2 = 0) : [x, adjacentMate p x] <:+: l := by
    obtain ⟨i, hi, hix⟩ := List.mem_map.mp hx
    have hmS : adjacentMate p x ∈ S := by
      obtain ⟨j, _, hj⟩ := List.mem_map.mp hm
      exact hj ▸ (e j).prop
    have hax : adjacentMate p x = finRotate (2 * p) x := adjacentMate_even_is_next x heven
    have hs : l.formPerm x = adjacentMate p x := by
      calc
        _ = l.formPerm (e i).val := congrArg l.formPerm hix.symm
        _ = _ := by
          have hh := formPerm_map_of_mem (f := fun j : Fin n ↦ (e j).val)
            (Subtype.val_injective.comp e.injective) (List.nodup_finRange _) hi
          change l.formPerm (e i).val = (e ((List.finRange n).formPerm i)).val at hh
          rw [hh, formPerm_finRange, hchart i, hstep]
          · rw [hix, ← hax]
          · rw [hix, ← hax]
            exact hmS
    rcases list_split_at_formPerm l hN hx ((adjacentMate_isWickPair p).2 x).symm hs with
      ⟨pre, post, eq⟩ | ⟨inner, eq⟩
    · exact ⟨pre, post, by rw [List.append_assoc]; exact eq.symm⟩
    · have hfirst : l.head? = some (e 0).val := by
        dsimp [l]
        rw [List.head?_map, List.head?_eq_getElem?]
        have hn : 0 < (List.finRange n).length := by
          simpa only [List.length_finRange] using NeZero.pos n
        rw [List.getElem?_eq_getElem hn]
        simp
      rw [eq] at hfirst
      have hEq : adjacentMate p x = (e 0).val := Option.some.inj hfirst
      have hl := hmin (e i)
      rw [hix, ← hEq] at hl
      change (adjacentMate p x).val ≤ x.val at hl
      rw [adjacentMate_val x, if_pos heven] at hl
      omega
  intro x hx hmate
  by_cases he : x.val % 2 = 0
  · exact Or.inl (hintact x hx hmate he)
  · have he' : (adjacentMate p x).val % 2 = 0 := by
      rw [adjacentMate_val x, if_neg he]
      omega
    have ha := adjacentMate_involutive p x
    have hmate' : adjacentMate p (adjacentMate p x) ∈ l := ha.symm ▸ hx
    have hh := hintact _ hmate hmate' he'
    rw [ha] at hh
    exact Or.inr hh

private def mapContourBlock {D E : Type*} (g : D → E) : ContourBlock D → ContourBlock E
  | .single x => .single (g x)
  | .pair x y => .pair (g x) (g y)

/-- The rooted face has a single fixed block pattern usable by every original coloring. -/
theorem exists_rooted_contour_pattern {S : Finset (Fin (2 * p))} [NeZero n]
    (e : Fin n ≃ ↥S) (f : Perm ↥S)
    (hchart : ∀ i, e (finRotate n i) = f (e i))
    (hmin : ∀ x : ↥S, (e 0).val ≤ x.val)
    (hstep : ∀ x : ↥S, finRotate (2 * p) x.val ∈ S →
      (f x).val = finRotate (2 * p) x.val) :
    ∃ blocks : List (ContourBlock (Fin n)), blocks.flatMap ContourBlock.darts = List.finRange n ∧
      (blocks.map ContourBlock.isPair).count false ≤ Sᶜ.card ∧
      ∀ {d : ℕ} (c : Fin p → Fin d) b, b ∈ blocks →
        b.sharedColor (fun i ↦ doubledColor c (e i).val) := by
  let F (i : Fin n) : Fin (2 * p) := (e i).val
  let l := (List.finRange n).map F
  have hF : Function.Injective F := Subtype.val_injective.comp e.injective
  have hlN : l.Nodup := (List.nodup_finRange _).map hF
  obtain ⟨B, hB, hcount, hmate⟩ := exists_contourBlocks (adjacentMate p)
    (adjacentMate_involutive p) (adjacentMate_isWickPair p).2 l hlN
    (original_mateAdjacency e f hchart hmin hstep)
  let g := Function.invFun F
  have hgf : Function.LeftInverse g F := Function.leftInverse_invFun hF
  let blocks := B.map (mapContourBlock g)
  have hflat : blocks.flatMap ContourBlock.darts = List.finRange n := by
    unfold blocks
    rw [List.flatMap_map, List.flatMap_congr
      (show ∀ b ∈ B, (mapContourBlock g b).darts = b.darts.map g from
        fun b _ ↦ by cases b <;> rfl), ← List.map_flatMap, hB]
    have hId : (fun x ↦ g (F x)) = id := funext hgf
    simp only [l, List.map_map, Function.comp_def, hId, List.map_id]
  have hS (x : Fin (2 * p)) : x ∈ l ↔ x ∈ S := by
    constructor
    · intro hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact (e j).prop
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x,hx⟩
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, congrArg Subtype.val hi⟩
  have hset : l.toFinset = S := by
    ext x
    rw [List.mem_toFinset, hS]
  have hT : (blocks.map ContourBlock.isPair) = B.map ContourBlock.isPair := by
    unfold blocks
    rw [List.map_map]
    apply List.map_congr_left
    intro b _
    cases b <;> rfl
  have hbound := card_adjacentMate_unmatched_le S
  rw [← hset, hlN.card_eq_countP] at hbound
  have hcount' : l.countP (fun z ↦ decide (adjacentMate p z ∉ l)) =
      l.countP (fun z ↦ decide (adjacentMate p z ∉ S)) := by
    apply List.countP_congr
    intro z _
    simp only [decide_eq_true_eq, not_congr (hS (adjacentMate p z))]
  refine ⟨blocks, hflat, ?_, ?_⟩
  · rw [hT, hcount, hcount']
    rw [hset] at hbound
    exact hbound
  · intro d c b hb
    obtain ⟨B',hB',rfl⟩ := List.mem_map.mp hb
    cases B' with
    | single x => trivial
    | pair x y =>
      have hh : adjacentMate p x = y := hmate _ hB'
      have hx : x ∈ l := hB ▸ List.mem_flatMap.mpr ⟨_, hB', by simp [ContourBlock.darts]⟩
      have hy : y ∈ l := hB ▸ List.mem_flatMap.mpr ⟨_, hB', by simp [ContourBlock.darts]⟩
      have hFg (z : Fin (2 * p)) (hz : z ∈ l) : F (g z) = z := by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
        rw [hgf]
      change doubledColor c (F (g x)) = doubledColor c (F (g y))
      rw [hFg x hx, hFg y hy, ← hh, doubledColor_adjacentMate]

end WignerDilation.OperatorProofs
