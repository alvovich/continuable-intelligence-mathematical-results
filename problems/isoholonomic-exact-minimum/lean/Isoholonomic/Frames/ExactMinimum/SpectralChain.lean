import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic

/-!
# The trace cost of a spectral chain

Each pair records the left and right gaps around one compression eigenvalue.
An interlacing chain starts at `x`, then passes through the compression
eigenvalue `x + u` and the next full eigenvalue `x + u + v`.
-/

namespace Isoholonomic.SpectralChain

/-- Full eigenvalues of the chain reconstructed from the first eigenvalue and its gaps. -/
noncomputable def fullEigenvalues (x : ℝ) : List (ℝ × ℝ) → List ℝ
  | [] => [x]
  | (u, v) :: gaps => x :: fullEigenvalues (x + u + v) gaps

/-- Compression eigenvalues reconstructed from the same gaps. -/
noncomputable def compressionEigenvalues (x : ℝ) : List (ℝ × ℝ) → List ℝ
  | [] => []
  | (u, v) :: gaps => (x + u) :: compressionEigenvalues (x + u + v) gaps

/-- Sum of right gaps. -/
def rightGapSum (gaps : List (ℝ × ℝ)) : ℝ :=
  (gaps.map Prod.snd).sum

/-- Triangular sum of products of left and right gaps. -/
noncomputable def chainCost : List (ℝ × ℝ) → ℝ
  | [] => 0
  | (u, v) :: gaps => u * (v + rightGapSum gaps) + chainCost gaps

/-- Difference of traces, interpreted as the bottom diagonal entry in an arrowhead realization. -/
theorem traceDifference_eq (x : ℝ) (gaps : List (ℝ × ℝ)) :
    (fullEigenvalues x gaps).sum - (compressionEigenvalues x gaps).sum =
      x + rightGapSum gaps := by
  induction gaps generalizing x with
  | nil => simp [fullEigenvalues, compressionEigenvalues, rightGapSum]
  | cons gap gaps ih =>
      rcases gap with ⟨u, v⟩
      simp only [fullEigenvalues, compressionEigenvalues, rightGapSum, List.map_cons,
        List.sum_cons]
      have h := ih (x + u + v)
      unfold rightGapSum at h
      linarith only [h]

/-- Squared spectral trace minus the squared compression trace, with the remaining diagonal
contribution removed, is twice the triangular gap cost. -/
theorem squareTrace_eq (x : ℝ) (gaps : List (ℝ × ℝ)) :
    ((fullEigenvalues x gaps).map (fun a => a ^ 2)).sum -
      ((compressionEigenvalues x gaps).map (fun a => a ^ 2)).sum -
      ((fullEigenvalues x gaps).sum - (compressionEigenvalues x gaps).sum) ^ 2 =
      2 * chainCost gaps := by
  simp only [traceDifference_eq]
  induction gaps generalizing x with
  | nil =>
      simp [fullEigenvalues, compressionEigenvalues, rightGapSum, chainCost]
  | cons gap gaps ih =>
      rcases gap with ⟨u, v⟩
      have h := ih (x + u + v)
      simp only [fullEigenvalues, compressionEigenvalues, List.map_cons, List.sum_cons,
        chainCost, rightGapSum] at h ⊢
      linear_combination h

/-- Both coordinates of the smaller gap are nonnegative, and neither exceeds its counterpart. -/
def GapLE (small large : ℝ × ℝ) : Prop :=
  0 ≤ small.1 ∧ 0 ≤ small.2 ∧ small.1 ≤ large.1 ∧ small.2 ≤ large.2

theorem rightGapSum_nonneg {small large : List (ℝ × ℝ)}
    (h : List.Forall₂ GapLE small large) : 0 ≤ rightGapSum small := by
  induction h with
  | nil => simp [rightGapSum]
  | cons hgap _ ih =>
      exact add_nonneg hgap.2.1 ih

theorem rightGapSum_mono {small large : List (ℝ × ℝ)}
    (h : List.Forall₂ GapLE small large) : rightGapSum small ≤ rightGapSum large := by
  induction h with
  | nil => rfl
  | cons hgap _ ih =>
      exact add_le_add hgap.2.2.2 ih

/-- Enlarging any nonnegative gap cannot decrease the triangular cost. -/
theorem chainCost_mono {small large : List (ℝ × ℝ)}
    (h : List.Forall₂ GapLE small large) : chainCost small ≤ chainCost large := by
  induction h with
  | nil => rfl
  | @cons smallHead largeHead smallTail largeTail hgap htail ih =>
      rcases smallHead with ⟨u, v⟩
      rcases largeHead with ⟨u', v'⟩
      rcases hgap with ⟨hu, hv, huu', hvv'⟩
      exact add_le_add (mul_le_mul huu' (add_le_add hvv' (rightGapSum_mono htail))
        (add_nonneg hv (rightGapSum_nonneg htail)) (hu.trans huu')) ih

/-- The minimal phase gaps. An identity eigenvalue contributes no required gap. -/
noncomputable def phaseGap (q : ℝ) : ℝ × ℝ :=
  if q = 0 then (0, 0) else (q, 1 - q)

theorem phaseGap_le {q u v : ℝ} {a b : ℤ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hleft : u = a + q) (hright : v = b - q) :
    GapLE (phaseGap q) (u, v) := by
  by_cases hq : q = 0
  · simp [phaseGap, hq, GapLE, hu, hv]
  · simp only [phaseGap, hq, if_false, GapLE]
    have ha : 0 ≤ a := by
      by_contra! ha
      have ha' : a ≤ -1 := by omega
      have haR : (a : ℝ) ≤ -1 := by exact_mod_cast ha'
      linarith
    have hb : 1 ≤ b := by
      by_contra! hb
      have hb' : b ≤ 0 := by omega
      have hbR : (b : ℝ) ≤ 0 := by exact_mod_cast hb'
      exact hq (by linarith)
    have haR : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
    exact ⟨hq0, by linarith, by linarith, by linarith⟩

/-- A chain whose nonnegative gaps have the prescribed fractional parts has at least the
triangular cost of the minimal phase gaps. This allows identity phases and weak interlacing. -/
theorem phase_cost_le {phases : List ℝ} {gaps : List (ℝ × ℝ)}
    (h : List.Forall₂ (fun (q : ℝ) gap =>
      0 ≤ q ∧ q < 1 ∧ 0 ≤ gap.1 ∧ 0 ≤ gap.2 ∧
        ∃ a b : ℤ, gap.1 = (a : ℝ) + q ∧ gap.2 = (b : ℝ) - q) phases gaps) :
    chainCost (phases.map phaseGap) ≤ chainCost gaps := by
  apply chainCost_mono
  induction h with
  | nil => exact .nil
  | cons hgap _ ih =>
      rcases hgap with ⟨hq0, hq1, hu, hv, a, b, hleft, hright⟩
      exact .cons (phaseGap_le hq0 hq1 hu hv hleft hright) ih

/-- A chain is represented by its initial full eigenvalue and pairs of compression and
subsequent full eigenvalues. Recover the gaps by subtracting consecutive coordinates. -/
noncomputable def adjacentGaps (start : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | (a, next) :: points => (a - start, next - a) :: adjacentGaps next points

theorem fullEigenvalues_adjacentGaps (start : ℝ) (points : List (ℝ × ℝ)) :
    fullEigenvalues start (adjacentGaps start points) = start :: points.map Prod.snd := by
  induction points generalizing start with
  | nil => rfl
  | cons point points ih =>
      rcases point with ⟨a, next⟩
      have h : start + (a - start) + (next - a) = next := by ring
      simp only [adjacentGaps, fullEigenvalues, List.map_cons, h, ih]

theorem compressionEigenvalues_adjacentGaps (start : ℝ) (points : List (ℝ × ℝ)) :
    compressionEigenvalues start (adjacentGaps start points) = points.map Prod.fst := by
  induction points generalizing start with
  | nil => rfl
  | cons point points ih =>
      rcases point with ⟨a, next⟩
      have h : start + (a - start) + (next - a) = next := by ring
      simp only [adjacentGaps, compressionEigenvalues, List.map_cons, h, ih]
      congr 1
      ring

/-- Interlacing coordinates with integer full eigenvalues and prescribed fractional parts
of compression eigenvalues. -/
noncomputable def SpectralData (start : ℤ) : List ℝ → List (ℝ × ℝ) → Prop
  | [], [] => True
  | q :: phases, (a, next) :: points =>
      0 ≤ q ∧ q < 1 ∧ (start : ℝ) ≤ a ∧ a ≤ next ∧
        ∃ l r : ℤ, a = (l : ℝ) + q ∧ next = r ∧ SpectralData r phases points
  | _, _ => False

theorem phase_gap_data {start : ℤ} {phases : List ℝ} {points : List (ℝ × ℝ)}
    (h : SpectralData start phases points) :
    List.Forall₂ (fun (q : ℝ) gap =>
      0 ≤ q ∧ q < 1 ∧ 0 ≤ gap.1 ∧ 0 ≤ gap.2 ∧
        ∃ a b : ℤ, gap.1 = (a : ℝ) + q ∧ gap.2 = (b : ℝ) - q)
      phases (adjacentGaps start points) := by
  induction phases generalizing start points with
  | nil =>
      cases points with
      | nil => exact .nil
      | cons => cases h
  | cons q phases ih =>
      cases points with
      | nil => cases h
      | cons point points =>
          rcases point with ⟨a, next⟩
          rcases h with ⟨hq0, hq1, hleft, hright, l, r, ha, hnext, htail⟩
          subst next
          refine .cons ⟨hq0, hq1, sub_nonneg.mpr hleft, sub_nonneg.mpr hright,
            l - start, r - l, ?_, ?_⟩ (ih htail)
          · push_cast
            linarith only [ha]
          · push_cast
            linarith only [ha]

/-- One chain's phase cost is lower bounded by its actual trace-square expression. -/
theorem phase_cost_le_of_spectral_data {start : ℤ} {phases : List ℝ}
    {points : List (ℝ × ℝ)} (h : SpectralData start phases points) :
    2 * chainCost (phases.map phaseGap) ≤
      (((start : ℝ) :: points.map Prod.snd).map (fun a => a ^ 2)).sum -
        ((points.map Prod.fst).map (fun a => a ^ 2)).sum -
        (((start : ℝ) :: points.map Prod.snd).sum - (points.map Prod.fst).sum) ^ 2 := by
  rw [← fullEigenvalues_adjacentGaps, ← compressionEigenvalues_adjacentGaps,
    squareTrace_eq]
  exact mul_le_mul_of_nonneg_left (phase_cost_le (phase_gap_data h)) (by norm_num)

/-- Contribution of two phases in the same chain, in their optimal relative order. -/
def pairKernel (q p : ℝ) : ℝ := min q p * (1 - max q p)

/-- The chain cost with each unordered pair charged its minimum possible contribution. -/
noncomputable def symmetricPhaseCost : List ℝ → ℝ
  | [] => 0
  | q :: qs => q * (1 - q) + (qs.map (pairKernel q)).sum + symmetricPhaseCost qs

private theorem phaseGap_fst (q : ℝ) : (phaseGap q).1 = q := by
  by_cases h : q = 0 <;> simp [phaseGap, h]

private theorem phaseGap_diag (q : ℝ) :
    (phaseGap q).1 * (phaseGap q).2 = q * (1 - q) := by
  by_cases h : q = 0 <;> simp [phaseGap, h]

private theorem phaseGap_pair_le {q p : ℝ} (hq : 0 ≤ q)
    (hq1 : q < 1) (hp1 : p < 1) :
    pairKernel q p ≤ (phaseGap q).1 * (phaseGap p).2 := by
  by_cases h : p = 0
  · simp [pairKernel, phaseGap, h, min_eq_right hq]
  · rw [phaseGap_fst]
    simp only [phaseGap, h, if_false, pairKernel]
    exact mul_le_mul (min_le_left _ _) (sub_le_sub_left (le_max_right q p) 1)
      (sub_nonneg.mpr (max_le hq1.le hp1.le)) hq

private theorem phaseGap_pair_eq {q p : ℝ} (hq : 0 ≤ q) (hle : q ≤ p) :
    pairKernel q p = (phaseGap q).1 * (phaseGap p).2 := by
  by_cases h : p = 0
  · have hq0 : q = 0 := le_antisymm (h ▸ hle) hq
    simp [pairKernel, phaseGap, h, hq0]
  · rw [phaseGap_fst]
    simp [phaseGap, h, pairKernel, min_eq_left hle, max_eq_right hle]

private theorem map_sum_le {α : Type*} (xs : List α) (f g : α → ℝ)
    (h : ∀ a ∈ xs, f a ≤ g a) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      exact add_le_add (h x (by simp)) (ih fun a ha => h a (by simp [ha]))

private theorem chainCost_map_phaseGap_cons (q : ℝ) (qs : List ℝ) :
    chainCost ((q :: qs).map phaseGap) =
      q * (1 - q) +
        (qs.map fun p => (phaseGap q).1 * (phaseGap p).2).sum +
        chainCost (qs.map phaseGap) := by
  rcases hq : phaseGap q with ⟨u, v⟩
  have hdiag : u * v = q * (1 - q) := by simpa [hq] using phaseGap_diag q
  simp only [List.map_cons, hq, chainCost, rightGapSum, List.map_map,
    List.sum_map_mul_left, mul_add, hdiag]
  rfl

/-- For every order of the same phases, each pair contributes at least the symmetric kernel. -/
theorem symmetricPhaseCost_le (phases : List ℝ)
    (h : ∀ q ∈ phases, 0 ≤ q ∧ q < 1) :
    symmetricPhaseCost phases ≤ chainCost (phases.map phaseGap) := by
  induction phases with
  | nil => rfl
  | cons q qs ih =>
      rw [symmetricPhaseCost, chainCost_map_phaseGap_cons]
      obtain ⟨hq, hq1⟩ := h q (by simp)
      have ht (p : ℝ) (hp : p ∈ qs) := h p (by simp [hp])
      exact add_le_add (add_le_add le_rfl
        (map_sum_le qs _ _ fun p hp => phaseGap_pair_le hq hq1 (ht p hp).2)) (ih ht)

/-- Sorting the phases attains the minimum contribution for every pair simultaneously. -/
theorem symmetricPhaseCost_eq_of_sorted (phases : List ℝ)
    (h : ∀ q ∈ phases, 0 ≤ q) (horder : phases.Pairwise (· ≤ ·)) :
    symmetricPhaseCost phases = chainCost (phases.map phaseGap) := by
  induction phases with
  | nil => rfl
  | cons q qs ih =>
      obtain ⟨hle, htail⟩ := List.pairwise_cons.mp horder
      rw [symmetricPhaseCost, chainCost_map_phaseGap_cons, ih (fun p hp => h p (by simp [hp]))
        htail]
      have hpairs : qs.map (pairKernel q) =
          qs.map (fun p => (phaseGap q).1 * (phaseGap p).2) :=
        List.map_congr_left fun p hp => phaseGap_pair_eq (h q (by simp)) (hle p hp)
      rw [hpairs]

open scoped BigOperators

/-- Replacing a common bottom diagonal value by the bottom trace of each chain only
decreases the total trace-square cost. -/
theorem sum_chainCost_le {ι : Type*} [Fintype ι]
    (starts : ι → ℝ) (gaps : ι → List (ℝ × ℝ)) (bottom : ℝ)
    (htrace : (∑ i : ι, ((fullEigenvalues (starts i) (gaps i)).sum -
      (compressionEigenvalues (starts i) (gaps i)).sum)) =
        (Fintype.card ι : ℝ) * bottom) :
    2 * (∑ i : ι, chainCost (gaps i)) ≤
      (∑ i : ι, (((fullEigenvalues (starts i) (gaps i)).map (fun a => a ^ 2)).sum -
        ((compressionEigenvalues (starts i) (gaps i)).map (fun a => a ^ 2)).sum)) -
        (Fintype.card ι : ℝ) * bottom ^ 2 := by
  let b (i : ι) :=
    (fullEigenvalues (starts i) (gaps i)).sum -
      (compressionEigenvalues (starts i) (gaps i)).sum
  change (∑ i : ι, b i) = _ at htrace
  have hs : 0 ≤ ∑ i : ι, (b i - bottom) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq (i : ι) : (b i - bottom) ^ 2 =
      b i ^ 2 - (2 * bottom) * b i + bottom ^ 2 := by ring
  simp only [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, htrace,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  rw [Finset.mul_sum]
  have hchain (i : ι) := (squareTrace_eq (starts i) (gaps i)).symm
  simp_rw [hchain]
  rw [Finset.sum_sub_distrib]
  change _ - (∑ i : ι, b i ^ 2) ≤ _
  nlinarith only [hs]

private theorem spectralData_phase_bounds {start : ℤ} {phases : List ℝ}
    {points : List (ℝ × ℝ)} (h : SpectralData start phases points) :
    ∀ q ∈ phases, 0 ≤ q ∧ q < 1 := by
  induction phases generalizing start points with
  | nil => simp
  | cons p phases ih =>
      cases points with
      | nil => cases h
      | cons point points =>
          rcases point with ⟨a, next⟩
          rcases h with ⟨hp0, hp1, _, _, _, r, _, _, htail⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨hp0, hp1⟩
          · exact ih htail q hq

/-- For any family of interlacing chains from a scalar-bottom sector, the symmetric
within-chain phase costs bound its spectral trace-square expression from below. -/
theorem sum_symmetricPhaseCost_le_of_spectral_data {ι : Type*} [Fintype ι]
    (starts : ι → ℤ) (points : ι → List (ℝ × ℝ)) (phases : ι → List ℝ)
    (bottom : ℝ) (hdata : ∀ i, SpectralData (starts i) (phases i) (points i))
    (htrace : (∑ i : ι, (((starts i : ℝ) :: (points i).map Prod.snd).sum -
      ((points i).map Prod.fst).sum)) = (Fintype.card ι : ℝ) * bottom) :
    2 * (∑ i : ι, symmetricPhaseCost (phases i)) ≤
      (∑ i : ι, ((((starts i : ℝ) :: (points i).map Prod.snd).map
        (fun a => a ^ 2)).sum - (((points i).map Prod.fst).map (fun a => a ^ 2)).sum)) -
        (Fintype.card ι : ℝ) * bottom ^ 2 := by
  let gaps (i : ι) := adjacentGaps (starts i) (points i)
  have hphase (i : ι) :
      symmetricPhaseCost (phases i) ≤ chainCost (gaps i) :=
    (symmetricPhaseCost_le _ (spectralData_phase_bounds (hdata i))).trans
      (phase_cost_le (phase_gap_data (hdata i)))
  have htrace' : (∑ i : ι, ((fullEigenvalues (starts i) (gaps i)).sum -
      (compressionEigenvalues (starts i) (gaps i)).sum)) =
        (Fintype.card ι : ℝ) * bottom := by
    simpa only [gaps, fullEigenvalues_adjacentGaps, compressionEigenvalues_adjacentGaps]
      using htrace
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hphase i)
    (show (0 : ℝ) ≤ 2 by norm_num)).trans ?_
  simpa only [gaps, fullEigenvalues_adjacentGaps, compressionEigenvalues_adjacentGaps]
    using sum_chainCost_le (fun i => (starts i : ℝ)) gaps bottom htrace'

#print axioms traceDifference_eq
#print axioms squareTrace_eq
#print axioms phase_cost_le_of_spectral_data
#print axioms sum_chainCost_le
#print axioms symmetricPhaseCost_le
#print axioms symmetricPhaseCost_eq_of_sorted
#print axioms sum_symmetricPhaseCost_le_of_spectral_data

end Isoholonomic.SpectralChain
