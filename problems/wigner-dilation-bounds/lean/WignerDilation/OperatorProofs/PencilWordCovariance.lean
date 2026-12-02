import WignerDilation.OperatorProofs.PencilNormalizedWord
import WignerDilation.OperatorProofs.PencilInternalWeights
import WignerDilation.OperatorProofs.PencilMixedWeightBound

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix Equiv MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- An explicitly fixed finite enumeration of the Wick matching subtype. -/
noncomputable def wickPairFinset (D : Type*) [Fintype D] :
    Finset {a : Perm D // IsWickPair a} := by
  classical
  exact Finset.univ

/-- Sum over the literal finite Wick matchings of the specified cyclic word. -/
noncomputable def cyclicWickWeightTotal {D C : Type*} [Fintype D]
    (N p : ℕ) (γ : Perm D) (c : D → C) : ℂ :=
  ∑ a ∈ wickPairFinset D, cyclicWickWeight N p γ a.1 c

/-- Sum over precisely those Wick matchings that connect the two trace words. -/
noncomputable def crossWickWeightTotal {L R C : Type*} [Fintype L] [Fintype R]
    (N p : ℕ) (γ : Perm (L ⊕ R)) (c : L ⊕ R → C) : ℂ := by
  classical
  exact ∑ a ∈ (wickPairFinset (L ⊕ R)).filter
      (fun a ↦ ¬ preservesTraceSummands a.1), cyclicWickWeight N p γ a.1 c

private theorem wickPairFinset_mem {D : Type*} [Fintype D]
    (a : {a : Perm D // IsWickPair a}) : a ∈ wickPairFinset D := by
  classical
  unfold wickPairFinset
  exact Finset.mem_univ a

open Classical in
private theorem sum_wickPairFinset_eq {D M : Type*} [Fintype D] [AddCommMonoid M]
    (w : {a : Perm D // IsWickPair a} → M) :
    (∑ a ∈ wickPairFinset D, w a) = ∑ a, w a := by
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext a
  exact iff_of_true (wickPairFinset_mem a) (Finset.mem_univ a)

theorem cyclicWickSum_split {L R C : Type*} [Fintype L] [Fintype R] (N p q : ℕ)
    (γ : Perm L) (δ : Perm R) (c : L → C) (e : R → C) :
    cyclicWickWeightTotal N (p + q) (sumCongr γ δ) (Sum.elim c e) =
      cyclicWickWeightTotal N p γ c * cyclicWickWeightTotal N q δ e +
        crossWickWeightTotal N (p + q) (sumCongr γ δ) (Sum.elim c e) := by
  classical
  let P := {a : Perm (L ⊕ R) // IsWickPair a}
  let w (a : P) := cyclicWickWeight N (p + q) (sumCongr γ δ) a.1 (Sum.elim c e)
  let K (a : P) := preservesTraceSummands a.1
  let S := wickPairFinset (L ⊕ R)
  let I := {a : Perm (L ⊕ R) // IsWickPair a ∧ preservesTraceSummands a}
  let φ : {a : P // K a} ≃ I :=
    { toFun := fun a ↦ ⟨a.1.1, ⟨a.1.2, a.2⟩⟩
      invFun := fun a ↦ ⟨⟨a.1, a.2.1⟩, a.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hIn : ∑ a ∈ S.filter K, w a =
      ∑ a : I, cyclicWickWeight N (p + q) (sumCongr γ δ) a.1 (Sum.elim c e) := by
    rw [← Finset.sum_subtype_eq_sum_filter]
    have ht : S.subtype K = (Finset.univ : Finset {a : P // K a}) := by
      ext a
      simp only [Finset.mem_subtype, Finset.mem_univ, iff_true]
      have ha : a.val ∈ S := wickPairFinset_mem a.val
      simpa only [Finset.mem_filter, a.property, and_true] using ha
    rw [ht]
    exact φ.sum_comp (fun a ↦ cyclicWickWeight N (p + q) (sumCongr γ δ) a.1 (Sum.elim c e))
  unfold cyclicWickWeightTotal crossWickWeightTotal
  rw [sum_wickPairFinset_eq (D := L), sum_wickPairFinset_eq (D := R)]
  change (∑ a ∈ S, w a) = _ + (∑ a ∈ S.filter (fun a ↦ ¬ K a), w a)
  rw [← sum_internal_cyclicWickWeight, ← hIn]
  exact (Finset.sum_filter_add_sum_filter_not S K w).symm

open Classical in
private theorem integral_evenWord_eq_cyclicSum
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {d N m p : ℕ} (hm : m + 1 = 2 * p) (g : Fin d × (Fin N × Fin N) → Ω → ℝ)
    (hI : iIndepFun g μ) (hg : ∀ j, HasLaw (g j) (gaussianReal 0 1) μ)
    (c : Fin (m + 1) → Fin d) :
    (∫ ω, normalizedGUEWord (fun j ↦ g j ω) c ∂μ) =
      (N : ℂ)⁻¹ * cyclicWickWeightTotal N p (finRotate (m + 1)) c := by
  unfold normalizedGUEWord cyclicWickWeightTotal
  rw [integral_normalizedTrace_colored_evenWord hm g hI hg c]
  apply congrArg ((N : ℂ)⁻¹ * ·)
  apply Finset.sum_congr
  · ext a
    exact iff_of_true (Finset.mem_univ a) (wickPairFinset_mem a)
  · intro a _
    unfold cyclicWickWeight
    split_ifs <;> rfl

open Classical in
theorem integral_twoWords_eq_cyclicSum
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {d N m n p : ℕ} (hLen : (m + 1) + (n + 1) = 2 * p)
    (g : Fin d × (Fin N × Fin N) → Ω → ℝ)
    (hI : iIndepFun g μ) (hg : ∀ j, HasLaw (g j) (gaussianReal 0 1) μ)
    (c : Fin (m + 1) → Fin d) (e : Fin (n + 1) → Fin d) :
    (∫ ω, normalizedGUEWord (fun j ↦ g j ω) c * normalizedGUEWord (fun j ↦ g j ω) e ∂μ) =
      ((N : ℂ)⁻¹) ^ 2 * cyclicWickWeightTotal N p
        (sumCongr (finRotate (m + 1)) (finRotate (n + 1))) (Sum.elim c e) := by
  let U (ω : Ω) := Matrix.trace (List.ofFn fun j ↦ gueMatrix (fun s ↦ g (c j, s) ω)).prod
  let V (ω : Ω) := Matrix.trace (List.ofFn fun j ↦ gueMatrix (fun s ↦ g (e j, s) ω)).prod
  let z : ℂ := (N : ℂ)⁻¹
  have hz (ω : Ω) : (z * U ω) * (z * V ω) = z ^ 2 * (U ω * V ω) := by ring
  change (∫ ω, (z * U ω) * (z * V ω) ∂μ) = _
  simp_rw [hz]
  rw [integral_const_mul, integral_colored_twoTrace_product hLen g hI hg c e]
  unfold cyclicWickWeightTotal
  apply congrArg (z ^ 2 * ·)
  apply Finset.sum_congr
  · ext a
    exact iff_of_true (Finset.mem_univ a) (wickPairFinset_mem a)
  · intro a _
    unfold cyclicWickWeight
    split_ifs <;> rfl

open Classical in
/-- Every cross-pair contribution is at most the inverse square after trace normalization. -/
theorem norm_crossWickWeightTotal_le {d N m n p : ℕ}
    (hLen : (m + 1) + (n + 1) = 2 * p) (hN : 0 < N)
    (c : Fin (m + 1) → Fin d) (e : Fin (n + 1) → Fin d) :
    ‖((N : ℂ)⁻¹)^2 * crossWickWeightTotal N p
      (sumCongr (finRotate (m + 1)) (finRotate (n + 1))) (Sum.elim c e)‖ ≤
      (Nat.card {a : Perm (Fin (m + 1) ⊕ Fin (n + 1)) // IsWickPair a} : ℝ) *
        ((N : ℝ)⁻¹) ^ 2 := by
  let D := Fin (m + 1) ⊕ Fin (n + 1)
  let P := {a : Perm D // IsWickPair a}
  let γ := sumCongr (finRotate (m + 1)) (finRotate (n + 1))
  let w (a : P) := cyclicWickWeight N p γ a.1 (Sum.elim c e)
  let z : ℂ := (N : ℂ)⁻¹
  classical
  unfold crossWickWeightTotal
  let G := (wickPairFinset D).filter fun a : P ↦ ¬ preservesTraceSummands a.1
  have hNorm : ‖z ^ 2 * (∑ a ∈ G, w a)‖ ≤ (G.card : ℝ) * ((N : ℝ)⁻¹) ^ 2 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ a ∈ G, ‖z ^ 2 * w a‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ G, ((N : ℝ)⁻¹) ^ 2 := by
        apply Finset.sum_le_sum
        intro a h
        have hNot : ¬ preservesTraceSummands a.1 := (Finset.mem_filter.mp h).2
        unfold w cyclicWickWeight
        split_ifs
        · exact norm_normalized_twoTrace_crossWeight_le hLen hN a.2 hNot
        · simp
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  apply hNorm.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change (G.card : ℝ) ≤ (Nat.card P : ℝ)
  exact_mod_cast ((Finset.card_le_univ G).trans_eq (Nat.card_eq_fintype_card (α := P)).symm)


set_option maxHeartbeats 1000000 in
-- Matching the independent finite Wick sums uses several elaborated Fintype instances.
open Classical in
/-- Exact cancellation of the internal pairings leaves only cross pairings in the
covariance of two even GUE trace words. Its absolute value is (O(N^{-2})). -/
theorem norm_covariance_normalizedGUEWords_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {d N m n p q : ℕ} (hN : 0 < N) (hm : m + 1 = 2 * p) (hn : n + 1 = 2 * q)
    (g : Fin d × (Fin N × Fin N) → Ω → ℝ)
    (hI : iIndepFun g μ) (hg : ∀ j, HasLaw (g j) (gaussianReal 0 1) μ)
    (c : Fin (m + 1) → Fin d) (e : Fin (n + 1) → Fin d) :
    let X ω := normalizedGUEWord (fun j ↦ g j ω) c
    let Y ω := normalizedGUEWord (fun j ↦ g j ω) e
    ‖(∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ)‖ ≤
      (Nat.card {a : Perm (Fin (m + 1) ⊕ Fin (n + 1)) // IsWickPair a} : ℝ) *
        ((N : ℝ)⁻¹) ^ 2 := by
  let γ := sumCongr (finRotate (m + 1)) (finRotate (n + 1))
  let z : ℂ := (N : ℂ)⁻¹
  let Lsum := cyclicWickWeightTotal N p (finRotate (m + 1)) c
  let Rsum := cyclicWickWeightTotal N q (finRotate (n + 1)) e
  have hLen : (m + 1) + (n + 1) = 2 * (p + q) := by omega
  dsimp only
  rw [integral_twoWords_eq_cyclicSum hLen g hI hg c e,
    integral_evenWord_eq_cyclicSum hm g hI hg c, integral_evenWord_eq_cyclicSum hn g hI hg e,
    cyclicWickSum_split]
  change ‖z ^ 2 * (Lsum * Rsum + crossWickWeightTotal N (p + q) γ (Sum.elim c e)) -
    (z * Lsum) * (z * Rsum)‖ ≤ _
  have hCancel (x y t : ℂ) : z ^ 2 * (x * y + t) - (z * x) * (z * y) = z ^ 2 * t := by ring
  rw [hCancel]
  exact norm_crossWickWeightTotal_le hLen hN c e

end WignerDilation.OperatorProofs
