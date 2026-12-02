import GuardedReachability.Policy
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.BigOperators

/-! # A bound on the bad coefficient sum from local weights

`∑_B α_B ≤ |U|^{|T|}` with `U` the enabled labels and `T` the nonroot states: a valid forest
is determined by its label and successor at each nonroot, so the sum is at most the sum over
all such choices, allowing cyclic ones. That sum is the product of the `|T|` local sums of
weights, and each local sum is `|U|` because every enabled row is stochastic.
-/

namespace GuardedReachability

open scoped BigOperators

variable {V A : Type*} [Fintype V] [Fintype A]

/-- The weight of one local choice of a label and a successor at the nonroot `v`. -/
noncomputable def localChoiceWeight (C : Context V A) (v : V) (x : Option A × V) : ℝ := by
  classical
  exact x.1.elim 0 fun a => if C.enabled a then C.transition v a x.2 else 0

/-- The local choices of a selection at the nonroots. -/
def localChoices (C : Context V A) (F : Selection V A) :
    {v // C.root v = none} → Option A × V :=
  fun v => (F.label v, F.next v)

omit [Fintype A] in
theorem coefficient_eq_localChoices {C : Context V A} {F : Selection V A} (hF : F.Valid C) :
    F.coefficient C = ∏ v, localChoiceWeight C v.val (localChoices C F v) := by
  classical
  unfold Selection.coefficient
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  rw [Finset.prod_subtype (p := fun v => C.root v = none)
    (Finset.univ.filter fun v => C.root v = none) (by simp)]
  refine Finset.prod_congr rfl fun v _ => ?_
  obtain ⟨a, ha, hen, _⟩ := (if_pos v.property) ▸ hF.1 v.val
  simp [localChoiceWeight, localChoices, ha, hen]

omit [Fintype V] [Fintype A] in
theorem localChoices_injOn (C : Context V A) {F G : Selection V A} (hF : F.Valid C)
    (hG : G.Valid C) (h : localChoices C F = localChoices C G) : F = G := by
  have hnext (v : V) : F.next v = G.next v := by
    by_cases hv : C.root v = none
    · exact congrArg Prod.snd (congrFun h ⟨v, hv⟩)
    · rw [Selection.fixed_at_root hF hv, Selection.fixed_at_root hG hv]
  have hlabel (v : V) : F.label v = G.label v := by
    by_cases hv : C.root v = none
    · exact congrArg Prod.fst (congrFun h ⟨v, hv⟩)
    · have hFv := hF.1 v
      have hGv := hG.1 v
      rw [if_neg hv] at hFv hGv
      rw [hFv.2, hGv.2]
  cases F
  cases G
  simp only [Selection.mk.injEq]
  exact ⟨funext hnext, funext hlabel⟩

open Classical in
/-- The bad coefficient sum is at most `|U|^{|T|}` when every enabled row at a nonroot is
nonnegative and sums to one. -/
theorem badForests_coefficient_le_local (C : Context V A) (s : V)
    (hnonneg : ∀ v a t, C.root v = none → C.enabled a → 0 ≤ C.transition v a t)
    (hrow : ∀ v a, C.root v = none → C.enabled a → ∑ t, C.transition v a t = 1) :
    ∑ B ∈ badForests C s, B.coefficient C ≤
      (Fintype.card {a // C.enabled a} : ℝ) ^ Fintype.card {v // C.root v = none} := by
  let T := {v // C.root v = none}
  let Q : (T → Option A × V) → ℝ := fun g => ∏ v, localChoiceWeight C v.val (g v)
  have hw (v : T) (x : Option A × V) : 0 ≤ localChoiceWeight C v.val x := by
    rcases x with ⟨_ | a, t⟩
    · simp [localChoiceWeight]
    · by_cases ha : C.enabled a
      · simpa [localChoiceWeight, ha] using hnonneg v.val a t v.property ha
      · simp [localChoiceWeight, ha]
  have hQ (g : T → Option A × V) : 0 ≤ Q g := Finset.prod_nonneg fun v _ => hw v (g v)
  have hlocal (v : T) :
      ∑ x : Option A × V, localChoiceWeight C v.val x = Fintype.card {a // C.enabled a} := by
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    simp only [localChoiceWeight, Option.elim_none, Finset.sum_const_zero, Option.elim_some,
      zero_add]
    calc
      ∑ a, ∑ t, (if C.enabled a then C.transition v.val a t else 0) =
          ∑ a, (if C.enabled a then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : C.enabled a
        · simp only [ha, if_true]
          exact hrow v.val a v.property ha
        · simp [ha]
      _ = Fintype.card {a // C.enabled a} := by
        rw [Finset.sum_boole, Fintype.card_subtype]
  calc
    ∑ B ∈ badForests C s, B.coefficient C = ∑ B ∈ badForests C s, Q (localChoices C B) :=
      Finset.sum_congr rfl fun B hB => coefficient_eq_localChoices (mem_badForests.mp hB).1
    _ = ∑ g ∈ (badForests C s).image (localChoices C), Q g := by
      rw [Finset.sum_image]
      intro F hF G hG h
      exact localChoices_injOn C (mem_badForests.mp hF).1 (mem_badForests.mp hG).1 h
    _ ≤ ∑ g, Q g := Finset.sum_le_univ_sum_of_nonneg hQ
    _ = ∏ v : T, ∑ x : Option A × V, localChoiceWeight C v.val x :=
      (Fintype.prod_sum fun v x => localChoiceWeight C (v : T).val x).symm
    _ = (Fintype.card {a // C.enabled a} : ℝ) ^ Fintype.card T := by
      rw [Finset.prod_congr rfl fun v _ => hlocal v, Finset.prod_const, Finset.card_univ]

end GuardedReachability
