import GuardedReachability.Forests
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace GuardedReachability

open scoped BigOperators

variable {V A I : Type*} [Fintype V] [Fintype A]

/-- A complete numeric branch has one prescribed good forest and one rank
inequality against each valid bad forest. -/
def Feasible (C : Context V A) (s : V) (G : Selection V A) (r : A → ℝ) : Prop :=
  G.Valid C ∧ G.Drains C s true ∧ (∀ a, 0 ≤ r a) ∧
    ∀ B : Selection V A, B.Valid C → B.Drains C s false → 1 ≤ B.cost C r - G.cost C r

/-- These are the semantic guards for a stored linear row. In a solver they
can be certified by the root map, enabled labels, and effective edge data. -/
def ForcesRow (C : Context V A) (s : V) (G B : Selection V A)
    (row : A → ℝ) : Prop :=
  B.Valid C ∧ B.Drains C s false ∧
    ∀ a, row a = (B.count C a : ℝ) - (G.count C a : ℝ)

theorem forced_row {C : Context V A} {s : V} {G B : Selection V A}
    {row r : A → ℝ} (h : ForcesRow C s G B row) (hr : Feasible C s G r) :
    1 ≤ ∑ a, row a * r a := by
  have eq : (∑ a, row a * r a) = B.cost C r - G.cost C r := by
    simp only [h.2.2, sub_mul, Finset.sum_sub_distrib, Selection.cost]
  rw [eq]
  exact hr.2.2.2 B h.1 h.2.1

/-- Positive-multiplier rows suffice. Coordinatewise nonpositivity handles
the rank nonnegativity inequalities without storing their multipliers. -/
theorem guarded_refutation {C : Context V A} {s : V} {G : Selection V A}
    (J : Finset I) (B : I → Selection V A) (row : I → A → ℝ) (multiplier : I → ℝ)
    (hnonneg : ∀ i ∈ J, 0 ≤ multiplier i)
    (hpositive : 0 < ∑ i ∈ J, multiplier i)
    (hcancel : ∀ a, ∑ i ∈ J, multiplier i * row i a ≤ 0)
    (hguard : ∀ i ∈ J, 0 < multiplier i → ForcesRow C s G (B i) (row i)) :
    ¬ ∃ r, Feasible C s G r := by
  rintro ⟨r, hr⟩
  have lower : (∑ i ∈ J, multiplier i) ≤ ∑ i ∈ J, multiplier i * (∑ a, row i a * r a) := by
    apply Finset.sum_le_sum
    intro i hi
    rcases (hnonneg i hi).eq_or_lt with hzero | hpos
    · simp [← hzero]
    · simpa using mul_le_mul_of_nonneg_left (forced_row (hguard i hi hpos) hr) hpos.le
  have upper : (∑ i ∈ J, multiplier i * (∑ a, row i a * r a)) ≤ 0 := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    exact Finset.sum_nonpos fun a _ => mul_nonpos_of_nonpos_of_nonneg (hcancel a) (hr.2.2.1 a)
  exact (not_lt_of_ge (lower.trans upper)) hpositive

omit [Fintype A] in
/-- For unchanged roots, a row can be transferred by rechecking only the
selected bad forest's used edges and labels in the new effective graph.
The new branch checks its prescribed good forest independently. -/
theorem transfer_row {C D : Context V A} {s : V} {G B : Selection V A}
    {row : A → ℝ} (h : ForcesRow C s G B row) (hroot : D.root = C.root)
    (hedge : ∀ v, D.root v = none → ∀ a, B.label v = some a →
      D.enabled a ∧ 0 < D.transition v a (B.next v)) :
    ForcesRow D s G B row := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro v
    by_cases hv : D.root v = none
    · have hc : C.root v = none := hroot ▸ hv
      obtain ⟨a, ha, _, _⟩ := (if_pos hc) ▸ h.1.1 v
      rw [if_pos hv]
      exact ⟨a, ha, hedge v hv a ha⟩
    · have hc : C.root v ≠ none := hroot ▸ hv
      rw [if_neg hv]
      have hold := h.1.1 v
      rw [if_neg hc] at hold
      exact hold
  · intro v
    simpa only [hroot] using h.1.2 v
  · simpa only [Selection.Drains, hroot] using h.2.1
  · intro a
    have eqCount (F : Selection V A) : F.count D a = F.count C a := by
      unfold Selection.count
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, congrFun hroot v]
    rw [eqCount, eqCount]
    exact h.2.2 a

/-- A family of guarded refutations gives support-wide rejection when it
covers every valid good choice at that support. -/
theorem covered_refutation {C : Context V A} {s : V}
    (hcover : ∀ G, G.Valid C → G.Drains C s true → ¬ ∃ r, Feasible C s G r) :
    ¬ ∃ G r, Feasible C s G r := by
  rintro ⟨G, r, h⟩
  exact hcover G h.1 h.2.1 ⟨r, h⟩

/-- The minimum bad forest separates a fixed branch. The data need only
supply a least-cost forest or a proof that no valid bad forest exists. -/
inductive BadMinimum (C : Context V A) (s : V) (r : A → ℝ) where
  | empty (absent : ∀ B : Selection V A, B.Valid C → ¬ B.Drains C s false)
  | found (B : Selection V A) (valid : B.Valid C) (bad : B.Drains C s false)
      (least : ∀ D : Selection V A, D.Valid C → D.Drains C s false →
        B.cost C r ≤ D.cost C r)

theorem check_badMinimum {C : Context V A} {s : V} {G : Selection V A} {r : A → ℝ}
    (hG : G.Valid C) (hgood : G.Drains C s true) (hr : ∀ a, 0 ≤ r a)
    (w : BadMinimum C s r) :
    Feasible C s G r ↔ match w with
      | .empty _ => True
      | .found B _ _ _ => 1 ≤ B.cost C r - G.cost C r := by
  cases w with
  | empty absent =>
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨hG, hgood, hr, fun B hB hb => (absent B hB hb).elim⟩
  | found B hB hbad hleast =>
    constructor
    · intro h
      exact h.2.2.2 B hB hbad
    · intro h
      exact ⟨hG, hgood, hr, fun D hD hd => h.trans (sub_le_sub_right (hleast D hD hd) _)⟩

end GuardedReachability
