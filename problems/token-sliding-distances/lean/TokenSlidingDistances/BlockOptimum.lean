import TokenSlidingDistances.Shortest.UpBlockOptimal
import Mathlib.Algebra.BigOperators.Intervals

/-! # The exact optimum of a covered increasing block

The exact local optimum of a covered increasing block `[a, b]` with clipped endpoints `σ, τ`
is `∑_{i=a+1}^{b} (2 d_i + 1{τ ≥ i} - 1{σ ≥ i})`, where `d_i ∈ {1, 2}` is the number of
required down crossings of edge `i`.
-/

namespace TokenSlidingDistances

/-- The number `d_i` of down crossings of edge `i` required in a covered increasing block. -/
def requiredDowns (demands : Finset (ℕ × ℕ)) (sigma tau i : ℕ) : ℕ :=
  1 + if marksBounce demands sigma tau i then 1 else 0

theorem descend_length_sum (a n : ℕ) (bounce : ℕ → Bool) :
    (descend a bounce n).length =
      ∑ i ∈ Finset.Ioc a (a + n), (1 + 2 * if bounce i then 1 else 0) := by
  induction n with
  | zero => simp [descend]
  | succ n ih =>
    rw [descend, List.length_append, ih, ← Nat.add_assoc,
      Finset.sum_Ioc_succ_top (Nat.le_add_right a n), Nat.add_comm]
    congr 1
    unfold downPiece
    split <;> simp_all

private theorem sum_Ioc_le_indicator {a b c : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    ∑ i ∈ Finset.Ioc a b, (if i ≤ c then (1 : ℤ) else 0) = (c : ℤ) - a := by
  rw [Finset.sum_boole]
  have hf : (Finset.Ioc a b).filter (fun i => i ≤ c) = Finset.Ioc a c := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    omega
  rw [hf, Nat.card_Ioc, Nat.cast_sub hac]

/-- The length of the canonical block walk in closed form. -/
theorem upBlock_length_formula {a b sigma tau : ℕ} (bounce : ℕ → Bool)
    (hsa : a ≤ sigma) (hsb : sigma ≤ b) (hta : a ≤ tau) (htb : tau ≤ b) :
    ((upBlock a b sigma tau bounce).length : ℤ) =
      ∑ i ∈ Finset.Ioc a b, ((2 * (1 + if bounce i then 1 else 0) : ℕ) +
        (if i ≤ tau then (1 : ℤ) else 0) - (if i ≤ sigma then (1 : ℤ) else 0)) := by
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_Ioc_le_indicator hta htb,
    sum_Ioc_le_indicator hsa hsb]
  have hdesc := descend_length_sum a (b - a) bounce
  rw [Nat.add_sub_of_le (hsa.trans hsb)] at hdesc
  have hsplit : ∑ i ∈ Finset.Ioc a b, (2 * (1 + if bounce i then 1 else 0) : ℕ) =
      ∑ i ∈ Finset.Ioc a b, (1 + 2 * if bounce i then 1 else 0) + (b - a) := by
    have hone : ∑ _i ∈ Finset.Ioc a b, (1 : ℕ) = b - a := by simp
    rw [← hone, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> rfl
  have hcast : ∑ i ∈ Finset.Ioc a b, ((2 * (1 + if bounce i then 1 else 0) : ℕ) : ℤ) =
      ((∑ i ∈ Finset.Ioc a b, (2 * (1 + if bounce i then 1 else 0) : ℕ) : ℕ) : ℤ) := by
    push_cast
    rfl
  rw [hcast, hsplit, ← hdesc, upBlock, List.length_append, List.length_append,
    ascend_length, ascend_length]
  push_cast [Nat.cast_sub hsb, Nat.cast_sub hta, Nat.cast_sub (hsa.trans hsb)]
  ring

/-- The exact local optimum of a covered increasing block: the canonical walk is a least-cost
walk serving every demand, and its cost is `∑_{i=a+1}^{b} (2 d_i + 1{τ ≥ i} - 1{σ ≥ i})`. -/
theorem upBlock_exact_local_optimum {a b sigma tau : ℕ} (demands : Finset (ℕ × ℕ))
    (hsa : a ≤ sigma) (hsb : sigma ≤ b) (hta : a ≤ tau) (htb : tau ≤ b)
    (hrange : ∀ d ∈ demands, a < d.1 ∧ d.1 ≤ d.2 ∧ d.2 ≤ b)
    (hcover : ∀ i, a < i → i ≤ b → ∃ d ∈ demands, d.1 < d.2 ∧ d.1 ≤ i ∧ i ≤ d.2) :
    IsLeast {c | ∃ other, Walk (LoggedEdge SplitEdge) c (sigma, []) (tau, other) ∧
        servesUpBlock demands other}
      (upBlock a b sigma tau (marksBounce demands sigma tau)).length ∧
    ((upBlock a b sigma tau (marksBounce demands sigma tau)).length : ℤ) =
      ∑ i ∈ Finset.Ioc a b, ((2 * requiredDowns demands sigma tau i : ℕ) +
        (if i ≤ tau then (1 : ℤ) else 0) - (if i ≤ sigma then (1 : ℤ) else 0)) := by
  refine ⟨⟨⟨_, upBlock_walk a b sigma tau _ (hsa.trans hsb) hsb hta,
      upBlock_all_demands demands hrange hcover⟩, ?_⟩, ?_⟩
  · rintro c ⟨other, hw, hs⟩
    exact upBlock_cost_optimal demands hsa hsb hta htb hcover hw hs
  · exact upBlock_length_formula _ hsa hsb hta htb

end TokenSlidingDistances
