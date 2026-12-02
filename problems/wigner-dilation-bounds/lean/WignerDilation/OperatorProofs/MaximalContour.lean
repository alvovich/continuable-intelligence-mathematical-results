import WignerDilation.OperatorProofs.ContourPeel
import WignerDilation.OperatorProofs.ContourListTransport
import WignerDilation.OperatorProofs.CyclicListCut
import WignerDilation.OperatorProofs.CycleChart

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv

universe u

private theorem length_eq_card_of_complete {D : Type u} [Fintype D]
    (l : List D) (hn : l.Nodup) (hall : ∀ x, x ∈ l) :
    l.length = Fintype.card D := by
  classical
  have h : l.toFinset = Finset.univ := by
    ext x
    simp [hall x]
  rw [← List.toFinset_card_of_nodup hn, h, Finset.card_univ]

private def MaximalContourLaw (p : ℕ) : Prop :=
  ∀ (D : Type u) [Fintype D] [LinearOrder D] (a : Perm D) (l : List D),
    IsWickPair a → Fintype.card D = 2 * p →
    (∀ x, x ∈ l) → l.Pairwise (· < ·) →
    Nat.card (PairOrbit (l.formPerm * a)) = p + 1 →
    AdjacentPairRemoval a l

private theorem transfer_peel {D : Type u} [Fintype D] [LinearOrder D]
    (p : ℕ) (ih : MaximalContourLaw.{u} p) (a : Perm D) (ha : IsWickPair a)
    (x : D) (l rest : List D) (hxy : a x = l.formPerm x) (hn : l.formPerm (a x) ≠ x)
    (horbits : Nat.card (PairOrbit (l.formPerm * a)) = (p + 1) + 1)
    (hcut : cutDarts l.formPerm [x, a x] = rest.formPerm)
    (hmem : ∀ z, z ∈ rest ↔ z ∈ peelDarts a x)
    (hpair : rest.Pairwise (· < ·)) (hlen : rest.length = 2 * p) :
    AdjacentPairRemoval a rest := by
  let E := ↥(peelDarts a x)
  let r : List E := rest.attachWith _ (fun z hz ↦ (hmem z).mp hz)
  let b := peelPairing a ha x
  have mr : r.map Subtype.val = rest := List.attachWith_map_subtype_val _
  have hpair' : r.Pairwise (· < ·) := by
    rw [← mr, List.pairwise_map] at hpair
    exact hpair
  have hr (z : E) : z ∈ r := by
    have hm : z.val ∈ r.map Subtype.val := mr ▸ (hmem z.val).mpr z.prop
    obtain ⟨w, hw, hval⟩ := List.mem_map.mp hm
    exact Subtype.ext hval ▸ hw
  have hd : Fintype.card E = 2 * p := by
    rw [← length_eq_card_of_complete r hpair'.nodup hr, List.length_attachWith, hlen]
  have hrF : r.formPerm = peelRotation l.formPerm a x := by
    apply Perm.ext
    intro z
    apply Subtype.ext
    change (r.formPerm z).val = cutDarts l.formPerm [x,a x] z.val
    rw [hcut, ← mr]
    exact (formPerm_map_of_mem Subtype.val_injective hpair'.nodup (hr z)).symm
  have hV := card_peelRotation_orbits_add_one (gamma := l.formPerm) ha x hxy hn
  have hW : Nat.card (PairOrbit (r.formPerm * b)) = p + 1 := by
    have hb : b ^ 2 = 1 := (peelPairing_isWickPair ha x).1
    rw [hrF, peelRotation_face ha x hxy hn, mul_assoc, ← pow_two, hb, mul_one]
    rw [horbits] at hV
    omega
  have hrec := ih E b r (peelPairing_isWickPair ha x) hd hr hpair' hW
  rw [← mr]
  exact hrec.map_of_intertwine Subtype.val (fun _ _ h ↦ h) (fun _ ↦ rfl)

private theorem adjacentPairRemoval_of_maximal_orbits_aux (p : ℕ) : MaximalContourLaw.{u} p := by
  induction p with
  | zero =>
    intro D _ _ a l ha hd hall hpair hV
    have hlen := length_eq_card_of_complete l hpair.nodup hall
    rw [hd] at hlen
    have hl : l = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    rw [hl]
    exact .nil
  | succ p ih =>
    intro D _ _ a l ha hd hall hpair hV
    have hlen : l.length = 2 * (p + 1) :=
      (length_eq_card_of_complete l hpair.nodup hall).trans hd
    by_cases hp : p = 0
    · subst p
      match l with
      | [x,y] =>
        have hab : a x = y := by
          have hm := hall (a x)
          simpa [ha.2 x] using hm
        have hlt : x < y := (List.pairwise_cons.mp hpair).1 _ List.mem_cons_self
        rw [← hab]
        exact .insert (before := []) (after := []) (hab ▸ hlt) .nil
      | [] => simp at hlen
      | [_] => simp at hlen
      | _ :: _ :: _ :: _ => simp at hlen
    · obtain ⟨x, hxy⟩ := exists_adjacent_wick_pair a l.formPerm ha hd (by omega)
      have hcycle (z : D) : l.formPerm.SameCycle x z :=
        hpair.nodup.isCycleOn_formPerm.2 (hall x) (hall z)
      have hc : 2 < Fintype.card D := by omega
      have hn : l.formPerm (a x) ≠ x := by
        rw [hxy]
        exact single_cycle_apply_apply_ne l.formPerm x hcycle hc
      have hi (z : D) : a (a z) = z := by
        simpa only [pow_two, Perm.mul_apply, Perm.one_apply] using
          congrArg (fun f : Perm D ↦ f z) ha.1
      rcases list_split_at_formPerm l hpair.nodup (hall x) ((ha.2 x).symm) hxy.symm with
        ⟨before, after, hl⟩ | ⟨inner, hl⟩
      · let rest := before ++ after
        have hcut : cutDarts l.formPerm [x,a x] = rest.formPerm := by
          rw [hl]
          exact cutDarts_formPerm_append_pair before after x (a x) (hl ▸ hpair.nodup)
        have hrp : rest.Pairwise (· < ·) := by
          apply List.Pairwise.sublist ?_ hpair
          rw [hl]
          exact ((List.sublist_cons_self (a x) after).cons x).append_left before
        have hlN : (before ++ x :: a x :: after).Nodup := hl ▸ hpair.nodup
        have hnot : x ∉ rest ∧ a x ∉ rest := by
          simp only [rest, List.mem_append]
          have hh := List.nodup_append.mp hlN
          have h₂ := List.nodup_cons.mp hh.2.1
          have h₃ := List.nodup_cons.mp h₂.2
          grind
        have hm (z : D) : z ∈ rest ↔ z ∈ peelDarts a x := by
          have hlz := hall z
          rw [hl] at hlz
          simp only [rest, peelDarts, Finset.mem_filter, Finset.mem_univ, true_and,
            List.mem_append, List.mem_cons] at *
          grind
        have hlen' : rest.length = 2 * p := by
          rw [hl] at hlen
          simp only [rest, List.length_append, List.length_cons] at hlen ⊢
          omega
        have hrec := transfer_peel p ih a ha x l rest hxy hn hV hcut hm hrp hlen'
        have hlt : x < a x := by
          have hh := (List.pairwise_append.mp (hl ▸ hpair)).2.1
          exact (List.pairwise_cons.mp hh).1 _ List.mem_cons_self
        rw [hl]
        exact .insert hlt hrec
      · have hcut : cutDarts l.formPerm [x,a x] = inner.formPerm := by
          rw [hl]
          exact cutDarts_formPerm_wrap_pair inner x (a x) (hl ▸ hpair.nodup)
        have hpl : (a x :: (inner ++ [x])).Pairwise (· < ·) := hl ▸ hpair
        have hnL := List.nodup_cons.mp hpl.nodup
        have hnR := List.nodup_append.mp hnL.2
        have hnot : x ∉ inner ∧ a x ∉ inner := by
          simp only [List.mem_append, List.mem_singleton] at hnL
          grind
        have hm (z : D) : z ∈ inner ↔ z ∈ peelDarts a x := by
          have hlz := hall z
          rw [hl] at hlz
          simp only [peelDarts, Finset.mem_filter, Finset.mem_univ, true_and,
            List.mem_append, List.mem_cons] at *
          grind
        have hrp : inner.Pairwise (· < ·) :=
          (List.pairwise_append.mp (List.pairwise_cons.mp hpl).2).1
        have hlen' : inner.length = 2 * p := by
          rw [hl] at hlen
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          omega
        have hrec := transfer_peel p ih a ha x l inner hxy hn hV hcut hm hrp hlen'
        have hlt : a x < x := (List.pairwise_cons.mp hpl).1 _
          (List.mem_append_right _ List.mem_cons_self)
        rw [hl]
        have hw : AdjacentPairRemoval a (a x :: (inner ++ [a (a x)])) :=
          .wrap (by rwa [hi x]) hrec
        simpa only [hi x] using hw

/-- The maximal Wick slice admits full adjacent-pair removal in its cyclic order. -/
theorem adjacentPairRemoval_of_maximal_orbits {D : Type u} [Fintype D] [LinearOrder D]
    {p : ℕ} (a : Perm D) (l : List D) (ha : IsWickPair a) (hd : Fintype.card D = 2 * p)
    (hall : ∀ x, x ∈ l) (hpair : l.Pairwise (· < ·))
    (hV : Nat.card (PairOrbit (l.formPerm * a)) = p + 1) :
    AdjacentPairRemoval a l := adjacentPairRemoval_of_maximal_orbits_aux p D a l ha hd hall hpair hV

end WignerDilation.OperatorProofs
