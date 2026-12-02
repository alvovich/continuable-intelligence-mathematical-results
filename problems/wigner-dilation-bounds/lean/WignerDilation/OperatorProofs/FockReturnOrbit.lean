import WignerDilation.OperatorProofs.FockAdjacentReturn
import WignerDilation.OperatorProofs.PeelOrbitExtension
import WignerDilation.OperatorProofs.CycleChart

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv

universe u v

variable {I : Type v}

def stackColor (op : WordStackOp I) : I :=
  match op with
  | .push i => i
  | .pop i => i

private theorem length_eq_card_of_complete {D : Type u} [Fintype D]
    (l : List D) (hn : l.Nodup) (hAll : ∀ x, x ∈ l) :
    l.length = Fintype.card D := by
  classical
  have h : l.toFinset = Finset.univ := by ext x; simp [hAll x]
  rw [← List.toFinset_card_of_nodup hn, h, Finset.card_univ]

private theorem card_pairOrbit_one {D : Type u} :
    Nat.card (PairOrbit (1 : Perm D)) = Nat.card D := by
  apply Nat.card_congr
  refine ⟨Quotient.lift id (fun x y h ↦ ?_), Quotient.mk _, ?_, fun _ ↦ rfl⟩
  · exact Perm.sameCycle_one.mp h
  · intro z
    induction z using Quotient.inductionOn
    rfl

private theorem lift_contour_action {D : Type u} [LinearOrder D] (f : D → WordStackOp I)
    {x y : D} (hxy : x < y) {i : I} (hx : f x = .pop i) (hy : f y = .push i)
    (a : Perm D) (hax : a x = y) (hay : a y = x)
    (hColor : ∀ z, z ≠ x → z ≠ y → stackColor (f (a z)) = stackColor (f z))
    (hAct : ∀ z, z ≠ x → z ≠ y → contourAction a (stackColor ∘ f) z = f z) :
    (∀ z, stackColor (f (a z)) = stackColor (f z)) ∧
      ∀ z, contourAction a (stackColor ∘ f) z = f z := by
  constructor <;> intro z
  · by_cases hz₁ : z = x
    · subst z
      rw [hax, hx, hy]
      rfl
    · by_cases hz₂ : z = y
      · subst z
        rw [hay, hx, hy]
        rfl
      · exact hColor z hz₁ hz₂
  · by_cases hz₁ : z = x
    · subst z
      simp only [contourAction, hax, hxy, if_true, Function.comp_apply, hx, stackColor]
    · by_cases hz₂ : z = y
      · subst z
        simp only [contourAction, hay, not_lt.mpr hxy.le, if_false, Function.comp_apply,
          hy, stackColor]
      · exact hAct z hz₁ hz₂

private def ReturningContourLaw (I : Type v) [DecidableEq I] (p : ℕ) : Prop :=
  ∀ (D : Type u) [Fintype D] [LinearOrder D] (f : D → WordStackOp I) (l : List D),
    (∀ z, z ∈ l) → l.Pairwise (· < ·) → l.length = 2 * (p + 1) →
    fockStackRun f l (some []) = some [] →
    ∃ a : Perm D, IsWickPair a ∧
      (∀ z, stackColor (f (a z)) = stackColor (f z)) ∧
      (∀ z, contourAction a (stackColor ∘ f) z = f z) ∧
      Nat.card (PairOrbit (l.formPerm * a)) = p + 2

variable [DecidableEq I]

private theorem returningContour_of_stack (p : ℕ) : ReturningContourLaw.{u, v} I p := by
  induction p with
  | zero =>
    intro D _ _ f l hAll hOrd hLen hReturn
    have hNonempty : l ≠ [] := by
      intro he
      simp [he] at hLen
    obtain ⟨before, after, x, y, i, rfl, hx, hy⟩ :=
      exists_adjacent_of_returning_stackRun f l hNonempty hReturn
    have hEmpty : before = [] ∧ after = [] := by
      simp only [List.length_append, List.length_cons] at hLen
      exact ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
    obtain ⟨rfl, rfl⟩ := hEmpty
    have hxy : x < y := (List.pairwise_cons.mp hOrd).1 _ List.mem_cons_self
    have hAll' (z : D) : z = x ∨ z = y := by
      simpa [eq_comm] using hAll z
    let a := swap x y
    have ha : IsWickPair a := by
      refine ⟨by simp [a, pow_two], fun z ↦ ?_⟩
      rcases hAll' z with rfl | rfl
      · simpa only [a, swap_apply_left] using hxy.ne'
      · simpa only [a, swap_apply_right] using hxy.ne
    have hAct := lift_contour_action f hxy hx hy a (swap_apply_left _ _) (swap_apply_right _ _)
      (fun z h₁ h₂ ↦ (Or.elim (hAll' z) h₁ h₂).elim)
      (fun z h₁ h₂ ↦ (Or.elim (hAll' z) h₁ h₂).elim)
    refine ⟨a, ha, hAct.1, hAct.2, ?_⟩
    rw [List.nil_append, List.formPerm_cons_cons]
    change Nat.card (PairOrbit (swap x y * 1 * a)) = _
    rw [mul_one, show a = swap x y from rfl, swap_mul_self, card_pairOrbit_one,
      Nat.card_eq_fintype_card, ← length_eq_card_of_complete [x, y] hOrd.nodup hAll]
    rfl
  | succ p ih =>
    intro D _ _ f l hAll hOrd hLen hReturn
    have hNonempty : l ≠ [] := by
      intro he
      simp [he] at hLen
    obtain ⟨before, after, x, y, i, rfl, hx, hy⟩ :=
      exists_adjacent_of_returning_stackRun f l hNonempty hReturn
    let E := {z : D // z ≠ x ∧ z ≠ y}
    let rest := before ++ after
    have hXY : x < y := (List.pairwise_cons.mp (List.pairwise_append.mp hOrd).2.1).1 _
      List.mem_cons_self
    have hL : (before ++ x :: y :: after).Nodup := hOrd.nodup
    have hMem (z : D) : z ∈ rest ↔ z ≠ x ∧ z ≠ y := by
      have hA := hAll z
      have hD := List.nodup_append.mp hL
      have hN := List.nodup_cons.mp hD.2.1
      have hN' := List.nodup_cons.mp hN.2
      simp only [rest, List.mem_append, List.mem_cons] at hA ⊢
      grind
    let r : List E := rest.attachWith _ (fun z hz ↦ (hMem z).mp hz)
    have hMap : r.map Subtype.val = rest := List.attachWith_map_subtype_val _
    have hAllR (z : E) : z ∈ r := by
      have hM : z.val ∈ r.map Subtype.val := hMap ▸ (hMem z.val).mpr z.property
      obtain ⟨w, hw, heq⟩ := List.mem_map.mp hM
      exact Subtype.ext heq ▸ hw
    have hOrdR : r.Pairwise (· < ·) := by
      have hSub : List.Sublist rest (before ++ x :: y :: after) :=
        ((List.sublist_cons_self y after).cons x).append_left before
      have hor := hOrd.sublist hSub
      rw [← hMap, List.pairwise_map] at hor
      exact hor
    have hLenR : r.length = 2 * (p + 1) := by
      rw [List.length_attachWith]
      simp only [rest, List.length_append, List.length_cons] at hLen ⊢
      omega
    have hRun : fockStackRun (f ∘ Subtype.val) r (some []) = some [] := by
      have ht := fockStackRun_delete_adjacent f before after x y i hx hy (some [])
      rw [hReturn] at ht
      change (r.foldr (fun z t ↦ t.bind (f z.val).eval) (some [])) = _
      change some [] = (rest.foldr (fun z t ↦ t.bind (f z).eval) (some [])) at ht
      rw [← hMap, List.foldr_map] at ht
      exact ht.symm
    obtain ⟨b, hb, hBColor, hBAct, hBO⟩ :=
      ih E (f ∘ Subtype.val) r hAllR hOrdR hLenR hRun
    let a := extendWickPair x y b
    have hAx : a x = y := extendWickPair_apply_left b
    have hAy : a y = x := extendWickPair_apply_right b
    have hAct := lift_contour_action f hXY hx hy a hAx hAy
      (fun z h₁ h₂ ↦ by
        let u : E := ⟨z, h₁, h₂⟩
        rw [extendWickPair_apply_subtype b u]
        exact hBColor u)
      (fun z h₁ h₂ ↦ by
        let u : E := ⟨z, h₁, h₂⟩
        unfold contourAction
        rw [extendWickPair_apply_subtype b u]
        exact hBAct u)
    refine ⟨a, extendWickPair_isWickPair hXY.ne hb, hAct.1, hAct.2, ?_⟩
    let γ := (before ++ x :: y :: after).formPerm
    have hCycle (z : D) : γ.SameCycle x z :=
      hL.isCycleOn_formPerm.2 (hAll x) (hAll z)
    have hSize : 2 < Fintype.card D := by
      rw [← length_eq_card_of_complete _ hL hAll, hLen]
      omega
    have hF : γ x = y := formPerm_append_pair before after x y hL
    have hNext : γ y ≠ x := fun h ↦
      (single_cycle_apply_apply_ne γ x hCycle hSize) ((congrArg γ hF).trans h)
    rw [card_rotationOrbit_extendWickPair before after hL hXY.ne hNext b hb r hMap hAllR]
    exact (congrArg (· + 1) hBO).trans (by omega)

/-- Every nonempty returning Fock stack run is represented by a genuine maximal
colored Wick pairing in the original cyclic order. -/
theorem maximal_colored_pairing_of_returning_fockStack {D : Type u} [Finite D] [LinearOrder D]
    {p : ℕ} (hp : 0 < p) (f : D → WordStackOp I) (l : List D) (hAll : ∀ z, z ∈ l)
    (hOrd : l.Pairwise (· < ·)) (hL : l.length = 2 * p)
    (hReturn : fockStackRun f l (some []) = some []) :
    ∃ a : Perm D, IsWickPair a ∧
      (∀ z, stackColor (f (a z)) = stackColor (f z)) ∧
      (∀ z, contourAction a (stackColor ∘ f) z = f z) ∧
      Nat.card (PairOrbit (l.formPerm * a)) = p + 1 := by
  let : Fintype D := Fintype.ofFinite D
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact returningContour_of_stack p D f l hAll hOrd hL hReturn

end WignerDilation.OperatorProofs
