import WignerDilation.OperatorProofs.PencilWordOrbitBound
import WignerDilation.OperatorProofs.OrbitJoin

namespace WignerDilation.OperatorProofs

open Equiv SimpleGraph

private theorem involutive_apply {D : Type*} {a : Perm D} (ha : a ^ 2 = 1) (x : D) :
    a (a x) = x := by
  simpa only [pow_two, Perm.mul_apply, Perm.one_apply] using congrArg (fun q : Perm D ↦ q x) ha

/-- The rotation orbit count of a single-face ribbon graph is bounded by the
number of genuine pair edges plus one, allowing fixed darts in the matching. -/
theorem card_rotation_orbits_le_support_half_of_single_face
    {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    {a gamma : Perm D} (ha : a ^ 2 = 1) (hCycle : ∀ u v, gamma.SameCycle u v) :
    2 * (Nat.card (RotationVertex (gamma * a)) - 1) ≤ a.support.card := by
  classical
  let s := gamma * a
  obtain ⟨T, hT, ht⟩ := exists_ribbon_spanningTree ha hCycle
  have hTree := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
  have hRep (e : T.edgeSet) : ∃ x : D,
      ribbonDartEdge s a x = e.val ∧ a x ≠ x := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.inductionOn
    rename_i u v
    have htAdj : T.Adj u v := (SimpleGraph.mem_edgeSet (G := T)).mp he
    obtain ⟨hne, x, hx, hy⟩ := hT htAdj
    refine ⟨x, ?_, ?_⟩
    · change s(rotationVertex (gamma * a) x, rotationVertex (gamma * a) (a x)) = _
      rw [hx, hy]
    · intro hfix
      exact hne (hx.symm.trans (hfix ▸ hy))
  let rep (e : T.edgeSet) : D := (hRep e).choose
  have hPartner (x : D) : ribbonDartEdge s a (a x) = ribbonDartEdge s a x := by
    simp only [ribbonDartEdge, involutive_apply ha, Sym2.eq_swap]
  let chooseDart (e : T.edgeSet × Bool) : D := if e.2 then a (rep e.1) else rep e.1
  have hEdge (e : T.edgeSet × Bool) : ribbonDartEdge s a (chooseDart e) = e.1.val := by
    rcases e with ⟨e, b⟩
    cases b <;> simp [chooseDart, hPartner, rep, (hRep e).choose_spec.1]
  have hInj : Function.Injective chooseDart := by
    rintro ⟨e, b⟩ ⟨f, c⟩ h
    have he : e = f := by
      apply Subtype.ext
      simpa only [hEdge] using congrArg (ribbonDartEdge s a) h
    subst f
    cases b <;> cases c
    · rfl
    · exact ((hRep e).choose_spec.2 h.symm).elim
    · exact ((hRep e).choose_spec.2 h).elim
    · rfl
  have hSupp (e : T.edgeSet × Bool) : chooseDart e ∈ a.support := by
    rw [Perm.mem_support]
    rcases e with ⟨e, b⟩
    cases b
    · exact (hRep e).choose_spec.2
    · simpa only [chooseDart, if_true, involutive_apply ha] using
        Ne.symm (hRep e).choose_spec.2
  let F (e : T.edgeSet × Bool) : {x : D // x ∈ a.support} := ⟨chooseDart e, hSupp e⟩
  have hCard := Nat.card_le_card_of_injective F (fun _ _ h ↦ hInj (congrArg Subtype.val h))
  have hBool : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  have hSuppCard : Nat.card {x : D // x ∈ a.support} = a.support.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Nat.card_prod, hBool, hSuppCard] at hCard
  omega

/-- Two trace cycles joined by a Wick pair lose two powers of matrix dimension
after normalization. This numerically exact orbit bound is the key covariance step. -/
theorem card_rotation_orbits_le_of_cross_trace_pair
    {D : Type*} [Fintype D] [Nonempty D]
    {a gamma : Perm D} (ha : IsWickPair a) {p : ℕ} (hD : Fintype.card D = 2 * p)
    (x : D) (hCross : ¬ gamma.SameCycle x (a x))
    (hFaces : ∀ z : D, gamma.SameCycle x z ∨ gamma.SameCycle (a x) z) :
    Nat.card (RotationVertex (gamma * a)) ≤ p := by
  classical
  let t := swap x (a x)
  let a' := t * a
  let gamma' := gamma * t
  have hc : Commute t a := by
    change t * a = a * t
    change _ = a * swap x (a x)
    rw [mul_swap_eq_swap_mul, involutive_apply ha.1, swap_comm]
  have hInv : a' ^ 2 = 1 := by
    change (t * a) ^ 2 = 1
    rw [hc.mul_pow, ha.1, mul_one, pow_two]
    exact swap_mul_self _ _
  have hSame : gamma' * a' = gamma * a := by
    change (gamma * t) * (t * a) = _
    rw [mul_assoc, ← mul_assoc t t, swap_mul_self, one_mul]
  have hFace : ∀ u v, gamma'.SameCycle u v := by
    intro u v
    have hConn (z : D) : gamma'.SameCycle x z := by
      apply (sameCycle_mul_swap_iff_joined gamma hCross x z).mpr
      rcases hFaces z with h | h
      · exact Relation.EqvGen.rel _ _ (.inl h)
      · exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ (.inr ⟨rfl, rfl⟩)) (Relation.EqvGen.rel _ _ (.inl h))
    exact (hConn u).symm.trans (hConn v)
  have hx : a' x = x := swap_apply_right x (a x)
  have hy : a' (a x) = a x := by
    change swap x (a x) (a (a x)) = _
    rw [involutive_apply ha.1, swap_apply_left]
  have hSub : a'.support ⊆ (Finset.univ.erase x).erase (a x) := by
    intro y h
    rw [Perm.mem_support] at h
    have h₁ : y ≠ x := fun he ↦ h (he.symm ▸ hx)
    have h₂ : y ≠ a x := fun he ↦ h (he.symm ▸ hy)
    exact Finset.mem_erase.mpr ⟨h₂, Finset.mem_erase.mpr ⟨h₁, Finset.mem_univ y⟩⟩
  have hCount := Finset.card_le_card hSub
  have hMem : a x ∈ (Finset.univ : Finset D).erase x :=
    Finset.mem_erase.mpr ⟨ha.2 x, Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem hMem, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ, hD] at hCount
  have hComb := card_rotation_orbits_le_support_half_of_single_face hInv hFace
  rw [hSame] at hComb
  have hp : 0 < p := by
    have hd : 0 < Fintype.card D := Fintype.card_pos
    omega
  omega

end WignerDilation.OperatorProofs
