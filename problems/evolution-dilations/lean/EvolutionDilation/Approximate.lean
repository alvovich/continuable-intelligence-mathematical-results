import EvolutionDilation.ChronologicalGram
import Mathlib.Topology.PartitionOfUnity

/-!
# Approximate invertible dilations

A finite partition of unity combines nearby future evaluation times. The
coefficients are independent of the input vector and the initial time.
-/

open ContinuousLinearMap Filter Set Topology
open scoped BigOperators

namespace EvolutionDilation

universe u v w
variable {𝕜 : Type v} [RCLike 𝕜]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Time interval for the evolution. -/
abbrev Times (b : ℝ) := Set.Icc (0 : ℝ) b

theorem isCompact_delta (b : ℝ) : IsCompact (Delta b) := by
  have hc : IsClosed (Delta b) :=
    (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_fst).inter
        (isClosed_le continuous_fst continuous_const))
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hc fun _ hp =>
    ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1, hp.2.1.trans hp.2.2⟩⟩

private theorem continuous_features {b : ℝ} {F : Type w} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : ℝ → ℝ → H →L[𝕜] H} (hT : IsEvolutionFamily b T)
    (f : Times b → H →L[𝕜] F) (hnorm : ∀ t x, ‖f t x‖ = ‖x‖)
    (hcompression : ∀ t s : Times b, s ≤ t → (f t).adjoint ∘L f s = T t s)
    (x : H) : Continuous (fun t => f t x) := by
  rw [continuous_iff_continuousAt]
  intro s
  let ts (t : Times b) : ℝ × ℝ := (max (t : ℝ) s, min (t : ℝ) s)
  have hts : Continuous ts :=
    (continuous_subtype_val.max continuous_const).prodMk
      (continuous_subtype_val.min continuous_const)
  have hm (t : Times b) : ts t ∈ Delta b :=
    ⟨le_min t.2.1 s.2.1, (min_le_left _ _).trans (le_max_left _ _), max_le t.2.2 s.2.2⟩
  have hp : Continuous (fun t => T (ts t).1 (ts t).2 x) :=
    (hT.sot x).comp_continuous hts hm
  have hc : Continuous (fun t => ‖x‖ ^ 2 -
      2 * RCLike.re (inner 𝕜 x (T (ts t).1 (ts t).2 x)) + ‖x‖ ^ 2) :=
    (continuous_const.sub
      ((RCLike.continuous_re.comp ((continuous_const (y := x)).inner hp)).const_mul 2)).add
      continuous_const
  have heq (t : Times b) : ‖f t x - f s x‖ ^ 2 =
      ‖x‖ ^ 2 - 2 * RCLike.re (inner 𝕜 x (T (ts t).1 (ts t).2 x)) + ‖x‖ ^ 2 := by
    rcases le_total s t with h | h
    · rw [norm_sub_sq (𝕜 := 𝕜), hnorm, hnorm, ← adjoint_inner_right]
      change _ = ‖x‖ ^ 2 - 2 * RCLike.re (inner 𝕜 x
        (T (max (t : ℝ) s) (min (t : ℝ) s) x)) + ‖x‖ ^ 2
      rw [max_eq_left (show (s : ℝ) ≤ t from h), min_eq_right (show (s : ℝ) ≤ t from h)]
      rw [← hcompression t s h]
      rfl
    · rw [norm_sub_rev, norm_sub_sq (𝕜 := 𝕜), hnorm, hnorm, ← adjoint_inner_right]
      change _ = ‖x‖ ^ 2 - 2 * RCLike.re (inner 𝕜 x
        (T (max (t : ℝ) s) (min (t : ℝ) s) x)) + ‖x‖ ^ 2
      rw [max_eq_right (show (t : ℝ) ≤ s from h), min_eq_left (show (t : ℝ) ≤ s from h)]
      rw [← hcompression s t h]
      rfl
  have hs := (Real.continuous_sqrt.comp hc).continuousAt (x := s)
  simp only [Function.comp_def, ← heq, Real.sqrt_sq (norm_nonneg _)] at hs
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using hs.tendsto)

/-- A fixed feature Hilbert space with strongly continuous isometries. -/
theorem exists_continuous_features {b : ℝ} {T : ℝ → ℝ → H →L[𝕜] H}
    (hT : IsEvolutionFamily b T) (hC : IsContractiveOn b T) :
    ∃ (F : Type (max u v)) (_ : NormedAddCommGroup F) (_ : InnerProductSpace 𝕜 F)
      (_ : CompleteSpace F) (f : Times b → H →L[𝕜] F),
      (∀ t x, ‖f t x‖ = ‖x‖) ∧ (∀ x, Continuous (fun t => f t x)) ∧
      (∀ t s : Times b, s ≤ t → (f t).adjoint ∘L f s = T t s) := by
  let K := chronologicalGram b T
  let _ : Fact K.PosSemidef := ⟨chronologicalGram_posSemidef hT hC⟩
  let F := KernelSpace K
  let f : Times b → H →L[𝕜] F := kernelFeature K
  have hcompression (t s : Times b) (h : s ≤ t) : (f t).adjoint ∘L f s = T t s :=
    (kernel_factorization K t s).symm.trans (chronologicalGram_apply_of_le h)
  have hnorm (t : Times b) (x : H) : ‖f t x‖ = ‖x‖ :=
    (f t).norm_map_iff_adjoint_comp_self.mpr ((hcompression t t le_rfl).trans
      (hT.diag t t.2)) x
  exact ⟨F, inferInstance, inferInstance, inferInstance, f, hnorm,
    continuous_features hT f hnorm hcompression, hcompression⟩

/-- Each point of the compact interval has a nearby future evaluation node.
At the right endpoint the last neighborhood includes its own node. -/
theorem exists_forward_partition {b δ : ℝ} (hδ : 0 < δ) :
    ∃ (nodes : Finset (Times b)) (w : Times b → Times b → ℝ),
      (∀ r, Continuous (w r)) ∧ (∀ r t, 0 ≤ w r t) ∧ (∀ t, ∑ r ∈ nodes, w r t = 1) ∧
      (∀ r t, r ∈ nodes → w r t ≠ 0 → t ≤ r ∧ (r : ℝ) - t < δ) := by
  classical
  let U (r : Times b) : Set (Times b) :=
    {t | (r : ℝ) - δ < t} ∩ if (r : ℝ) = b then univ else {t | (t : ℝ) < r}
  have hUopen (r : Times b) : IsOpen (U r) := by
    apply (isOpen_lt continuous_const continuous_subtype_val).inter
    split
    · exact isOpen_univ
    · exact isOpen_lt continuous_subtype_val continuous_const
  have hcover : univ ⊆ ⋃ r, U r := by
    intro t _
    by_cases ht : (t : ℝ) = b
    · exact mem_iUnion.mpr ⟨t, by simp [U, ht, hδ]⟩
    · have htb := lt_of_le_of_ne t.2.2 ht
      obtain ⟨r, htr, hr⟩ := exists_between (lt_min htb (by linarith : (t : ℝ) < t + δ))
      refine mem_iUnion.mpr ⟨⟨r, t.2.1.trans htr.le, (hr.trans_le (min_le_left _ _)).le⟩, ?_⟩
      refine ⟨?_, ?_⟩
      · have := hr.trans_le (min_le_right b ((t : ℝ) + δ))
        change r - δ < (t : ℝ)
        linarith
      · simp [ne_of_lt (hr.trans_le (min_le_left _ _)), htr]
  obtain ⟨nodes, hnodes⟩ := isCompact_univ.elim_finite_subcover U hUopen hcover
  have hsubcover : univ ⊆ ⋃ r : nodes, U r := by
    intro t ht
    obtain ⟨r, hr⟩ := mem_iUnion.mp (hnodes ht)
    obtain ⟨hrn, hrt⟩ := mem_iUnion.mp hr
    exact mem_iUnion.mpr ⟨⟨r, hrn⟩, hrt⟩
  obtain ⟨p, hp⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun r : nodes => U r) (fun r => hUopen r) hsubcover
  let w (r t : Times b) : ℝ := if h : r ∈ nodes then p ⟨r, h⟩ t else 0
  refine ⟨nodes, w, fun r => ?_, fun r t => ?_, fun t => ?_, fun r t hr hn => ?_⟩
  · by_cases h : r ∈ nodes
    · simpa [w, h] using (p ⟨r, h⟩).continuous
    · simpa [w, h] using (continuous_const : Continuous (fun _ : Times b => (0 : ℝ)))
  · by_cases h : r ∈ nodes
    · simpa [w, h] using p.nonneg ⟨r, h⟩ t
    · simp [w, h]
  · rw [← Finset.sum_attach]
    simpa [w, finsum_eq_sum_of_fintype] using p.sum_eq_one (Set.mem_univ t)
  · have hpt : p ⟨r, hr⟩ t ≠ 0 := by simpa [w, hr] using hn
    have hu : t ∈ U r := hp ⟨r, hr⟩
      (subset_closure (show t ∈ Function.support (p ⟨r, hr⟩) from hpt))
    have hforward : t ≤ r := by
      change (t : ℝ) ≤ (r : ℝ)
      by_cases h : (r : ℝ) = b
      · rw [h]
        exact t.2.2
      · exact (show (t : ℝ) < (r : ℝ) by simpa [U, h] using hu.2).le
    exact ⟨hforward, sub_lt_comm.mp hu.1⟩

/-- A single intermediate Hilbert space suffices for uniformly contractive
approximate factorizations. The output maps are continuous in operator norm
and the error tends to zero uniformly on the time triangle for each vector. -/
theorem exists_approximate_invertible_dilation {b : ℝ}
    {T : ℝ → ℝ → H →L[𝕜] H} (hT : IsEvolutionFamily b T) (hC : IsContractiveOn b T) :
    ∃ (F : Type (max u v)) (_ : NormedAddCommGroup F) (_ : InnerProductSpace 𝕜 F)
      (_ : CompleteSpace F) (J : Times b → H →L[𝕜] F) (Q : ℕ → Times b → F →L[𝕜] H),
      (∀ t x, ‖J t x‖ = ‖x‖) ∧ (∀ x, Continuous (fun t => J t x)) ∧
      (∀ n, Continuous (Q n)) ∧ (∀ n t, ‖Q n t‖ ≤ 1) ∧
      ∀ x : H, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t s : Times b, s ≤ t →
        ‖Q n t (J s x) - T t s x‖ < ε := by
  classical
  obtain ⟨F, _, _, _, J, hnorm, hJc, hcompression⟩ := exists_continuous_features hT hC
  let δ (n : ℕ) : ℝ := 1 / (n + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  choose nodes w hwc hwp hws hwf using fun n => exists_forward_partition (b := b) (hδ n)
  let Q (n : ℕ) (t : Times b) : F →L[𝕜] H :=
    ∑ r ∈ nodes n, (RCLike.ofReal (K := 𝕜) (w n r t)) • (J r).adjoint
  have hJnorm (r : Times b) : ‖(J r).adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (J r).opNorm_le_bound zero_le_one fun x => by simp [hnorm]
  refine ⟨F, inferInstance, inferInstance, inferInstance, J, Q, hnorm, hJc, ?_, ?_, ?_⟩
  · intro n
    exact continuous_finsetSum _ fun r _ => by
      have hcoef : Continuous (fun t => RCLike.ofReal (K := 𝕜) (w n r t)) :=
        RCLike.continuous_ofReal.comp (hwc n r)
      exact hcoef.smul (continuous_const (y := (J r).adjoint))
  · intro n t
    calc
      ‖Q n t‖ ≤ ∑ r ∈ nodes n, ‖(RCLike.ofReal (K := 𝕜) (w n r t)) • (J r).adjoint‖ :=
        norm_sum_le _ _
      _ ≤ ∑ r ∈ nodes n, w n r t := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hwp n r t)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hJnorm r) (hwp n r t)
      _ = 1 := hws n t
  · intro x ε hε
    obtain ⟨d, hd, hmod⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_delta b).uniformContinuousOn_of_continuous (hT.sot x)) (ε / 2) (by linarith)
    have hδlim : Tendsto δ atTop (𝓝 0) := by
      simpa [δ, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_natCast_atTop_atTop (R := ℝ)))
    filter_upwards [hδlim.eventually_lt_const hd] with n hnd
    intro t s hst
    have hmem : ((t : ℝ), (s : ℝ)) ∈ Delta b := ⟨s.2.1, hst, t.2.2⟩
    have hsum : ∑ r ∈ nodes n, RCLike.ofReal (K := 𝕜) (w n r t) = 1 := by
      rw [← map_sum (algebraMap ℝ 𝕜), hws, map_one]
    have heq : Q n t (J s x) - T t s x =
        ∑ r ∈ nodes n, (RCLike.ofReal (K := 𝕜) (w n r t)) • ((J r).adjoint (J s x) - T t s x) := by
      simp only [Q, sum_apply, smul_apply, smul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_smul, hsum, one_smul]
    calc
      ‖Q n t (J s x) - T t s x‖ ≤
          ∑ r ∈ nodes n,
            ‖(RCLike.ofReal (K := 𝕜) (w n r t)) • ((J r).adjoint (J s x) - T t s x)‖ := by
        rw [heq]
        exact norm_sum_le _ _
      _ ≤ ∑ r ∈ nodes n, w n r t * (ε / 2) := by
        refine Finset.sum_le_sum fun r hr => ?_
        by_cases hw : w n r t = 0
        · simp [hw]
        obtain ⟨htr, hrt⟩ := hwf n r t hr hw
        have hsr := hst.trans htr
        have hrmem : ((r : ℝ), (s : ℝ)) ∈ Delta b := ⟨s.2.1, hsr, r.2.2⟩
        have hdist : dist ((r : ℝ), (s : ℝ)) ((t : ℝ), (s : ℝ)) < d := by
          rw [dist_prod_same_right, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ r from htr))]
          exact hrt.trans hnd
        have hcomp : (J r).adjoint (J s x) = T r s x :=
          congrArg (fun A : H →L[𝕜] H => A x) (hcompression r s hsr)
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hwp n r t)]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [hcomp, ← dist_eq_norm] using (hmod _ hrmem _ hmem hdist).le)
          (hwp n r t)
      _ = ε / 2 := by rw [← Finset.sum_mul, hws, one_mul]
      _ < ε := by linarith

end EvolutionDilation
