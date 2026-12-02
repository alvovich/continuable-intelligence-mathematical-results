import SparseMomentExtension.RationalFeasibility.BlandNoCycle
import Mathlib.Data.Finset.Max
import Mathlib.Order.Monotone.Basic

/-!
# No repeated basis along a finite Bland trace

The objective identities force every closed-basis trace to stay at one primal
point. Basis membership changes only at the entering and leaving coordinates.
The greatest changed variable then contradicts `greatest_change_impossible`.
-/

namespace RationalFeasibility.Tableau

open Matrix

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}

/-- A pivot inserts exactly the entering coordinate and removes exactly the leaving one. -/
theorem basic_pivot_iff (s : State A b) (r : Fin m) (c j : Fin n)
    (hp : 0 < s.table r c)
    (hmin : ∀ i, 0 < s.table i c → s.rhs r / s.table r c ≤ s.rhs i / s.table i c) :
    IsBasic (pivot s r c hp hmin) j ↔ c = j ∨ (IsBasic s j ∧ s.basis r ≠ j) := by
  change (∃ i, Function.update s.basis r c i = j) ↔ _
  constructor
  · rintro ⟨i, hi⟩
    by_cases hir : i = r
    · subst i
      exact Or.inl (by simpa using hi)
    · have hb : s.basis i = j := by simpa [Function.update_of_ne hir] using hi
      exact Or.inr ⟨⟨i, hb⟩, fun hr => hir ((basis_injective s) (hb.trans hr.symm))⟩
  · rintro (hc | ⟨⟨i, hi⟩, hr⟩)
    · exact ⟨r, by simpa using hc⟩
    · have hir : i ≠ r := fun h => hr (h ▸ hi)
      exact ⟨i, by simpa [Function.update_of_ne hir] using hi⟩

variable (f : ℕ → State A b) (cost : Fin n → ℚ) (R : ℕ → Fin m) (C : ℕ → Fin n)
  (L : ℕ)
  (hc : ∀ i < L, entering (f i) cost = some (C i))
  (hr : ∀ i < L, leaving (f i) (C i) = some (R i))
  (hn : ∀ i (hi : i < L), f (i + 1) =
    pivot (f i) (R i) (C i) (leaving_some (f i) (C i) (R i) (hr i hi)).1
      (fun j hj => ((leaving_some (f i) (C i) (R i) (hr i hi)).2 j hj).1))

include hr hn in
/-- The trace's membership transition is an exact two-coordinate update. -/
theorem trace_basic (i : ℕ) (hi : i < L) (j : Fin n) :
    IsBasic (f (i + 1)) j ↔ C i = j ∨ (IsBasic (f i) j ∧ (f i).basis (R i) ≠ j) := by
  rw [hn i hi]
  exact basic_pivot_iff _ _ _ _ _ _

include hc hr hn in
/-- Every state in a repeated-basis trace has the same primal point. -/
theorem trace_point_constant (hB : (f 0).basis = (f L).basis) :
    ∀ i ≤ L, primal (f i) = primal (f 0) := by
  have hstep : ∀ i < L, cost ⬝ᵥ primal (f (i + 1)) ≤ cost ⬝ᵥ primal (f i) := by
    intro i hi
    rw [hn i hi]
    exact objective_pivot_le _ _ _ _ _ (entering_some (f i) cost (C i) (hc i hi)).1 _
  have hanti : Antitone (fun i => cost ⬝ᵥ primal (f (min i L))) := by
    apply antitone_nat_of_succ_le
    intro i
    by_cases hi : i < L
    · simpa [Nat.min_eq_left (by omega : i + 1 ≤ L), Nat.min_eq_left hi.le]
        using hstep i hi
    · simp [Nat.min_eq_right (by omega : L ≤ i), Nat.min_eq_right (by omega : L ≤ i + 1)]
  have hend : cost ⬝ᵥ primal (f 0) = cost ⬝ᵥ primal (f L) :=
    congrArg (fun x => cost ⬝ᵥ x) (primal_eq_of_basis_eq (f 0) (f L) hB)
  have heq : ∀ i ≤ L, cost ⬝ᵥ primal (f i) = cost ⬝ᵥ primal (f 0) := by
    intro i hi
    have ha := hanti (Nat.zero_le i)
    have hb := hanti hi
    simp only [Nat.min_eq_left hi, Nat.min_self, Nat.zero_min] at ha hb
    exact le_antisymm ha (hend ▸ hb)
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have hip : i < L := by omega
    have hs : primal (f (i + 1)) = primal (f i) := by
      rw [hn i hip]
      apply primal_pivot_eq_of_objective_eq _ cost _ _ _
        (entering_some (f i) cost (C i) (hc i hip)).1
      rw [← hn i hip]
      exact (heq (i + 1) hi).trans (heq i hip.le).symm
    exact hs.trans (ih hip.le)

include hr hn in
/-- If a coordinate never enters, its basis membership can only decrease. -/
theorem trace_back (j : Fin n) (hno : ∀ i < L, C i ≠ j) :
    ∀ a k, a ≤ k → k ≤ L → IsBasic (f k) j → IsBasic (f a) j := by
  intro a k
  induction k with
  | zero =>
    intro ha hL hj
    have he : a = 0 := by omega
    simpa [he] using hj
  | succ k ih =>
    intro ha hL hj
    by_cases he : a = k + 1
    · simpa [he] using hj
    · have hk : k < L := by omega
      have hprev := ((trace_basic f R C L hr hn k hk j).mp hj).resolve_left (hno k hk)
      exact ih (by omega) hk.le hprev.1

include hr hn in
/-- If a coordinate never leaves, its basis membership can only increase. -/
theorem trace_forward (j : Fin n) (hno : ∀ i < L, (f i).basis (R i) ≠ j) :
    ∀ a k, a ≤ k → k ≤ L → IsBasic (f a) j → IsBasic (f k) j := by
  intro a k
  induction k with
  | zero =>
    intro ha hL hj
    have he : a = 0 := by omega
    simpa [he] using hj
  | succ k ih =>
    intro ha hL hj
    by_cases he : a = k + 1
    · simpa [← he] using hj
    · have hk : k < L := by omega
      exact (trace_basic f R C L hr hn k hk j).mpr
        (Or.inr ⟨ih (by omega) hk.le hj, hno k hk⟩)

include hr hn in
/-- In a closed-basis trace, each leaving variable also enters somewhere. -/
theorem trace_leave_enters (hB : (f 0).basis = (f L).basis) (i : ℕ) (hi : i < L) :
    ∃ k < L, C k = (f i).basis (R i) := by
  by_contra h
  push Not at h
  let j := (f i).basis (R i)
  have hback := trace_back f R C L hr hn j h
  have h0 : IsBasic (f 0) j := hback 0 i (Nat.zero_le i) hi.le ⟨R i, rfl⟩
  have hL : IsBasic (f L) j := by simpa only [IsBasic, ← hB] using h0
  have hafter := hback (i + 1) L (by omega) le_rfl hL
  rcases (trace_basic f R C L hr hn i hi j).mp hafter with he | he
  · exact h i hi he
  · exact he.2 rfl

include hc hr hn in
/-- In a closed-basis trace, each entering variable also leaves somewhere. -/
theorem trace_enter_leaves (hB : (f 0).basis = (f L).basis) (i : ℕ) (hi : i < L) :
    ∃ k < L, (f k).basis (R k) = C i := by
  by_contra h
  push Not at h
  have hforward := trace_forward f R C L hr hn (C i) h
  have hafter : IsBasic (f (i + 1)) (C i) :=
    (trace_basic f R C L hr hn i hi (C i)).mpr (Or.inl rfl)
  have hL : IsBasic (f L) (C i) := hforward (i + 1) L (by omega) le_rfl hafter
  have h0 : IsBasic (f 0) (C i) := by simpa only [IsBasic, hB] using hL
  obtain ⟨r, hri⟩ := hforward 0 i (Nat.zero_le i) hi.le h0
  exact entering_nonbasic (f i) cost (C i) (hc i hi) r hri

include hc hr hn in
/-- A nonempty Bland trace cannot return to its starting ordered basis. -/
theorem no_closed_trace (hL : 0 < L) (hB : (f 0).basis = (f L).basis) : False := by
  let E := (Finset.range L).image C
  have hE : E.Nonempty := ⟨C 0, Finset.mem_image.mpr ⟨0, by simpa, rfl⟩⟩
  obtain ⟨v, hvE, hvmax⟩ := Finset.exists_max_image E id hE
  obtain ⟨k, hk, hkv⟩ := Finset.mem_image.mp hvE
  have hkL : k < L := Finset.mem_range.mp hk
  have henter : ∀ i < L, C i ≤ v := fun i hi =>
    hvmax (C i) (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
  have hleave : ∀ i < L, (f i).basis (R i) ≤ v := by
    intro i hi
    obtain ⟨j, hj, hji⟩ := trace_leave_enters f R C L hr hn hB i hi
    rw [← hji]
    exact henter j hj
  obtain ⟨a, ha, hav⟩ := trace_enter_leaves f cost R C L hc hr hn hB k hkL
  rw [hkv] at hav
  have hlt : C a < (f a).basis (R a) := by
    rw [hav]
    exact lt_of_le_of_ne (henter a ha)
      (fun h => entering_nonbasic (f a) cost (C a) (hc a ha) (R a) (hav.trans h.symm))
  have hpoint := trace_point_constant f cost R C L hc hr hn hB
  apply greatest_change_impossible (f a) (f k) cost (R a) (C a)
    (hc a ha) (hr a ha) (by rw [hav, ← hkv]; exact hc k hkL)
    ((hpoint a ha.le).trans (hpoint k hkL.le).symm) hlt
  intro j hj
  have hvj : v < j := by simpa [hav] using hj
  have hnoenter : ∀ i < L, C i ≠ j :=
    fun i hi => ne_of_lt ((henter i hi).trans_lt hvj)
  have hnoleave : ∀ i < L, (f i).basis (R i) ≠ j :=
    fun i hi => ne_of_lt ((hleave i hi).trans_lt hvj)
  have hb := trace_back f R C L hr hn j hnoenter
  have hf := trace_forward f R C L hr hn j hnoleave
  exact ⟨fun h => hf 0 k (Nat.zero_le k) hkL.le (hb 0 a (Nat.zero_le a) ha.le h),
    fun h => hf 0 a (Nat.zero_le a) ha.le (hb 0 k (Nat.zero_le k) hkL.le h)⟩

end RationalFeasibility.Tableau
