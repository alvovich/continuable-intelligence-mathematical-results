import WignerDilation.Support.LatticeCost
import WignerDilation.Support.SpectralGap
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-! # Closed positive matrix moment cones and exact binary support -/

namespace WignerDilation.Support.PositiveMoments

open scoped BigOperators ComplexOrder
open Matrix Filter

variable {Q : Type*}

/-- Positive semidefiniteness is closed in the actual finite matrix topology. -/
theorem isClosed_positive : IsClosed {A : Matrix Q Q ℂ | A.PosSemidef} := by
  change IsClosed {A : Matrix Q Q ℂ | A.IsHermitian ∧ ∀ x : Q →₀ ℂ,
    0 ≤ x.sum fun i xi => x.sum fun j xj => star xi * A i j * xj}
  simp only [Set.ofPred_and, Set.ofPred_forall]
  apply IsClosed.inter
  · exact isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  · apply isClosed_iInter
    intro x
    exact isClosed_le continuous_const (by unfold Finsupp.sum; fun_prop)

/-- Unconditionally convergent positive matrices have a positive sum. -/
theorem positive_hasSum {ι : Type*} (W : ι → Matrix Q Q ℂ) (hW : ∀ i, (W i).PosSemidef)
    {S : Matrix Q Q ℂ} (hS : HasSum W S) : S.PosSemidef := by
  exact isClosed_positive.mem_of_tendsto hS
    (Eventually.of_forall fun s => Matrix.posSemidef_sum _ fun i _ => hW i)

/-- The matrix continuation excess is positive under the first two moment identities.
No scalar normalization, contraction, or finiteness of the frequency support is needed. -/
theorem moment_gap (W : ℤ → Matrix Q Q ℂ) (hW : ∀ n, (W n).PosSemidef)
    {P S : Matrix Q Q ℂ}
    (hP : HasSum (fun (n : ℤ) => (n : ℝ) • W n) P)
    (hS : HasSum (fun (n : ℤ) => ((n : ℝ) ^ 2) • W n) S) :
    (S - P).PosSemidef := by
  have hc : HasSum (fun n => (LatticeCost.cost n : ℝ) • W n) (S - P) := by
    refine (hS.sub hP).congr_fun fun n => ?_
    rw [← sub_smul]
    congr 1
    simp only [LatticeCost.cost, Int.cast_mul, Int.cast_sub, Int.cast_one]
    ring
  exact positive_hasSum _ (fun n => (hW n).smul
    (by exact_mod_cast LatticeCost.cost_nonneg n)) hc

section Finite
variable [Fintype Q]

/-- Zero real trace annihilates a positive matrix, including the zero-size matrix. -/
theorem zero_real_trace_iff (A : Matrix Q Q ℂ) (hA : A.PosSemidef) :
    A.trace.re = 0 ↔ A = 0 := by
  constructor
  · intro h
    apply hA.trace_eq_zero_iff.mp
    apply Complex.ext
    · simpa using h
    · have hi := (RCLike.nonneg_iff.mp hA.trace_nonneg).2
      simpa using hi
  · rintro rfl
    simp

/-- Trace moments are derived by a continuous linear functional. -/
theorem hasSum_real_trace {ι : Type*} (W : ι → Matrix Q Q ℂ) {S : Matrix Q Q ℂ}
    (hS : HasSum W S) : HasSum (fun i => (W i).trace.re) S.trace.re :=
  hS.map (Complex.reAddGroupHom.comp (Matrix.traceAddMonoidHom Q ℂ))
    (Complex.continuous_re.comp continuous_id.matrix_trace)

omit [Fintype Q] in
/-- A nonnegative scalar cost has zero positive matrix sum exactly on its zero-cost support.
This applies to any index type, not only integer frequencies. -/
theorem positive_cost_zero_iff [Finite Q] {ι : Type*} (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (W : ι → Matrix Q Q ℂ) (hW : ∀ i, (W i).PosSemidef)
    {S : Matrix Q Q ℂ} (hS : HasSum (fun i => c i • W i) S) :
    S = 0 ↔ ∀ i, c i ≠ 0 → W i = 0 := by
  let _ := Fintype.ofFinite Q
  have ht : HasSum (fun i => c i * (W i).trace.re) S.trace.re := by
    simpa only [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using hasSum_real_trace _ hS
  have hw (i : ι) : 0 ≤ (W i).trace.re := (RCLike.nonneg_iff.mp (hW i).trace_nonneg).1
  constructor
  · intro hz i hi
    have hp : 0 < c i := lt_of_le_of_ne (hc i) (Ne.symm hi)
    have hle := le_hasSum ht i (fun j _ => mul_nonneg (hc j) (hw j))
    rw [hz] at hle
    have htr : (W i).trace.re = 0 := by
      simp only [Matrix.trace_zero, Complex.zero_re] at hle
      nlinarith [hw i]
    exact (zero_real_trace_iff _ (hW i)).mp htr
  · intro h
    have hz (i : ι) : c i • W i = 0 := by
      by_cases hi : c i = 0
      · rw [hi, zero_smul]
      · rw [h i hi, smul_zero]
    exact hS.unique (by
      simpa only [hz] using (hasSum_zero : HasSum (fun _ : ι => (0 : Matrix Q Q ℂ)) 0))

omit [Fintype Q] in
/-- Exact equality in the matrix integer moment bound is precisely binary support. -/
theorem moment_equality [Finite Q] (W : ℤ → Matrix Q Q ℂ) (hW : ∀ n, (W n).PosSemidef)
    {P S : Matrix Q Q ℂ}
    (hP : HasSum (fun (n : ℤ) => (n : ℝ) • W n) P)
    (hS : HasSum (fun (n : ℤ) => ((n : ℝ) ^ 2) • W n) S) :
    S = P ↔ ∀ n, n ≠ 0 → n ≠ 1 → W n = 0 := by
  let _ := Fintype.ofFinite Q
  have hp : HasSum (fun (n : ℤ) => (n : ℝ) * (W n).trace.re) P.trace.re := by
    simpa only [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using hasSum_real_trace _ hP
  have hs : HasSum (fun (n : ℤ) => (n : ℝ) ^ 2 * (W n).trace.re) S.trace.re := by
    simpa only [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using hasSum_real_trace _ hS
  have hw (n : ℤ) : 0 ≤ (W n).trace.re := (RCLike.nonneg_iff.mp (hW n).trace_nonneg).1
  have hh := (SpectralGap.moment_gap (fun n => (W n).trace.re) hw hp hs).2
  constructor
  · intro h n h₀ h₁
    exact (zero_real_trace_iff (W n) (hW n)).mp (hh.mp (by rw [h]) n h₀ h₁)
  · intro h
    have he : S.trace.re = P.trace.re := hh.mpr fun n h₀ h₁ => by simp [h n h₀ h₁]
    have hz : (S - P).trace.re = 0 := by simp [Matrix.trace_sub, he]
    exact sub_eq_zero.mp ((zero_real_trace_iff (S - P) (moment_gap W hW hP hS)).mp hz)

end Finite

end WignerDilation.Support.PositiveMoments
