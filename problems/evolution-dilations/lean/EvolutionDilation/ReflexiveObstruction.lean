import EvolutionDilation.Approximate
import EvolutionDilation.Counterexample.Witness
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# An obstruction to exact factorization through a reflexive space
-/

open ContinuousLinearMap Filter NormedSpace Set Topology

namespace EvolutionDilation

universe u v w
variable {𝕜 : Type v} [RCLike 𝕜]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The weak-star limit of an eventually prescribed family of bounded linear evaluations
can be realized in the original space when it is reflexive. -/
private theorem realize_evaluations (z : ℕ → Y) (M : ℝ) (hM : ∀ n, ‖z n‖ ≤ M)
    (hreflexive : Function.Surjective (inclusionInDoubleDual 𝕜 Y))
    {ι : Type*} (g : ι → StrongDual 𝕜 Y) (a : ι → 𝕜)
    (h : ∀ i, ∀ᶠ n in atTop, g i (z n) = a i) :
    ∃ y : Y, ∀ i, g i y = a i := by
  let B := StrongDual 𝕜 Y
  let S : Set B := {f | ‖f‖ < 1}
  let K : Set (WeakDual 𝕜 B) := WeakDual.polar 𝕜 S
  have hS : S ∈ 𝓝 (0 : B) := by
    apply IsOpen.mem_nhds
    · exact isOpen_lt continuous_norm continuous_const
    · simp [S]
  have hK : IsCompact K := WeakDual.isCompact_polar 𝕜 hS
  let r : ℝ := max M 0 + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hMr : M ≤ r := by dsimp [r]; linarith [le_max_left M 0]
  let A : 𝕜 := RCLike.ofReal r
  let z₀ (n : ℕ) : Y := A⁻¹ • z n
  let z' (n : ℕ) : WeakDual 𝕜 B :=
    StrongDual.toWeakDual (inclusionInDoubleDual 𝕜 Y (z₀ n))
  have hz (n : ℕ) : z' n ∈ K := by
    change z' n ∈ WeakDual.polar 𝕜 S
    rw [WeakDual.polar_def]
    intro f hf
    change ‖f (z₀ n)‖ ≤ 1
    have hf' : ‖f‖ ≤ 1 := le_of_lt hf
    have hn : ‖z₀ n‖ ≤ 1 := by
      dsimp [z₀]
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hr, ← div_eq_inv_mul]
      exact (div_le_one hr).mpr ((hM n).trans hMr)
    exact (le_opNorm _ _).trans (mul_le_one₀ hf' (norm_nonneg _) hn)
  have hz' : ∀ᶠ n in atTop, z' n ∈ K := Eventually.of_forall hz
  obtain ⟨y', _, hy'⟩ := hK.exists_mapClusterPt (le_principal_iff.mpr hz')
  obtain ⟨y, hy⟩ := hreflexive (WeakDual.toStrongDual y')
  have hA : A ≠ 0 := RCLike.ofReal_ne_zero.mpr hr.ne'
  refine ⟨A • y, fun i => ?_⟩
  have hclosed : IsClosed {z'' : WeakDual 𝕜 B | z'' (g i) = A⁻¹ * a i} :=
    isClosed_eq (WeakDual.eval_continuous _) continuous_const
  have hevent : ∀ᶠ n in atTop, z' n ∈ {z'' : WeakDual 𝕜 B | z'' (g i) = A⁻¹ * a i} := by
    filter_upwards [h i] with n hn
    change g i (A⁻¹ • z n) = A⁻¹ * a i
    rw [map_smul, hn, smul_eq_mul]
  have hval := hclosed.mem_of_mapClusterPt hy' hevent
  change y' (g i) = A⁻¹ * a i at hval
  have hyeval := congrArg (fun f : StrongDual 𝕜 B => f (g i)) hy
  change g i y = y' (g i) at hyeval
  rw [map_smul, hyeval, hval, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hA, one_mul]

private theorem bounded_slices {b : ℝ} (J : Times b → H →L[𝕜] Y)
    (hJ : ∀ x, Continuous (fun s => J s x)) : ∃ C : ℝ, ∀ s, ‖J s‖ ≤ C := by
  apply banach_steinhaus
  intro x
  have hrange : IsCompact (range fun s => J s x) := isCompact_range (hJ x)
  obtain ⟨C, hC⟩ := hrange.isBounded.subset_closedBall (0 : Y)
  exact ⟨C, fun s => by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hC (mem_range_self s)⟩

private theorem exp_time_pos {b : ℝ} (hb : 0 < b) (n : ℕ) :
    0 < b * Real.exp (-(n : ℝ)) := mul_pos hb (Real.exp_pos _)

private noncomputable def timeSeq {b : ℝ} (hb : 0 < b) (n : ℕ) : Times b :=
  ⟨b * Real.exp (-(n : ℝ)), (exp_time_pos hb n).le,
    mul_le_of_le_one_right hb.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n)))⟩

private theorem timeSeq_tendsto {b : ℝ} (hb : 0 < b) :
    Tendsto (timeSeq hb) atTop (𝓝 (⟨0, le_rfl, hb.le⟩ : Times b)) := by
  apply tendsto_subtype_rng.mpr
  have hn : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [timeSeq, mul_zero, Function.comp_def] using
    (Real.tendsto_exp_atBot.comp hn).const_mul b

namespace IncomingData

omit [CompleteSpace H] in
private theorem shifted_output (D : IncomingData 𝕜 H) {t s : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (w : H) :
    D.T t s (D.U (Real.log s) (D.Q w)) = D.U (Real.log t) (D.Q w) := by
  have ht := hs.trans_le hst
  have hlog : -Real.log t + Real.log s ≤ 0 := by
    linarith [Real.log_le_log hs hst]
  rw [D.T_pos ht, D.E_pos hs, D.U_cancel', D.Q_idem, ← D.U_add, D.incoming _ hlog, sub_self,
    zero_add]

omit [CompleteSpace H] in
private theorem shift_inner_tendsto (D : IncomingData 𝕜 H) (w z : H) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n => inner 𝕜 (D.U (Real.log (timeSeq hb n)) (D.Q w)) z) atTop (𝓝 0) := by
  have hneg : Tendsto (fun n => -Real.log (timeSeq hb n : ℝ)) atTop atTop := by
    have hlog (n : ℕ) : -Real.log (timeSeq hb n : ℝ) = (n : ℝ) - Real.log b := by
      change -Real.log (b * Real.exp (-(n : ℝ))) = _
      rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [funext hlog]
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ))
      (a + Real.log b)] with n hn
    linarith
  have hinner (n : ℕ) : inner 𝕜 (D.U (Real.log (timeSeq hb n)) (D.Q w)) z =
      inner 𝕜 (D.Q w) (D.Q (D.U (-Real.log (timeSeq hb n : ℝ)) z)) := by
    set l := Real.log (timeSeq hb n : ℝ)
    calc
      _ = inner 𝕜 (D.U l (D.Q w)) (D.U l (D.U (-l) z)) := by rw [D.U_cancel]
      _ = inner 𝕜 (D.Q w) (D.U (-l) z) := D.U_inner _ _ _
      _ = _ := by
        rw [← sub_eq_zero, ← inner_sub_right]
        exact D.Q_orth _ _
  rw [funext hinner]
  have hc : Continuous (fun x : H => inner 𝕜 (D.Q w) x) :=
    continuous_const.inner continuous_id
  simpa only [Function.comp_def, inner_zero_right] using
    (hc.continuousAt (x := 0)).tendsto.comp ((D.vanish z).comp hneg)

/-- A nonzero incoming vector precludes exact strongly continuous factors through
every normed space whose canonical map to its bidual is onto. -/
theorem no_reflexive_factorization (D : IncomingData 𝕜 H) {b : ℝ} (hb : 0 < b)
    (w : H) (hw : D.Q w ≠ 0)
    (hreflexive : Function.Surjective (inclusionInDoubleDual 𝕜 Y))
    (J : Times b → H →L[𝕜] Y) (Q : Times b → Y →L[𝕜] H)
    (hJ : ∀ x, Continuous (fun s => J s x)) (hQ : ∀ y, Continuous (fun t => Q t y)) :
    ¬ ∀ t s : Times b, s ≤ t → Q t ∘L J s = D.T t s := by
  intro hfactor
  obtain ⟨C, hC⟩ := bounded_slices J hJ
  let z (n : ℕ) : Y := J (timeSeq hb n) (D.U (Real.log (timeSeq hb n)) (D.Q w))
  have hz (n : ℕ) : ‖z n‖ ≤ C * ‖D.Q w‖ := by
    dsimp [z]
    simpa only [D.U_norm] using
      le_of_opNorm_le (J (timeSeq hb n)) (hC _) (D.U (Real.log (timeSeq hb n)) (D.Q w))
  let I := {t : Times b // 0 < (t : ℝ)}
  let g (i : I × StrongDual 𝕜 H) : StrongDual 𝕜 Y := i.2 ∘L Q i.1.1
  let a (i : I × StrongDual 𝕜 H) : 𝕜 := i.2 (D.U (Real.log (i.1.1 : ℝ)) (D.Q w))
  have hs0 : Tendsto (fun n => (timeSeq hb n : ℝ)) atTop (𝓝 0) :=
    continuous_subtype_val.continuousAt.tendsto.comp (timeSeq_tendsto hb)
  have hf (i : I × StrongDual 𝕜 H) : ∀ᶠ n in atTop, g i (z n) = a i := by
    filter_upwards [hs0.eventually_lt_const i.1.2] with n hn
    have hs := exp_time_pos hb n
    have hst : timeSeq hb n ≤ i.1.1 := hn.le
    have heq := congrArg (fun A : H →L[𝕜] H =>
      A (D.U (Real.log (timeSeq hb n : ℝ)) (D.Q w))) (hfactor i.1.1 _ hst)
    have hout : Q i.1.1 (z n) = D.U (Real.log (i.1.1 : ℝ)) (D.Q w) :=
      heq.trans (D.shifted_output hs hn.le w)
    exact congrArg i.2 hout
  obtain ⟨y, hy⟩ := realize_evaluations z _ hz hreflexive g a hf
  have heq (n : ℕ) : Q (timeSeq hb n) y = D.U (Real.log (timeSeq hb n)) (D.Q w) := by
    apply (inclusionInDoubleDualLi (E := H) 𝕜).injective
    ext f
    exact hy (⟨timeSeq hb n, exp_time_pos hb n⟩, f)
  let t₀ : Times b := ⟨0, le_rfl, hb.le⟩
  have hlimit : Tendsto (fun n => D.U (Real.log (timeSeq hb n)) (D.Q w)) atTop
      (𝓝 (Q t₀ y)) :=
    ((hQ y).continuousAt.tendsto.comp (timeSeq_tendsto hb)).congr heq
  have hc : Continuous (fun x : H => inner 𝕜 x (Q t₀ y)) :=
    continuous_id.inner continuous_const
  have hinner := (hc.continuousAt (x := Q t₀ y)).tendsto.comp hlimit
  have hzero : inner 𝕜 (Q t₀ y) (Q t₀ y) = 0 :=
    tendsto_nhds_unique hinner (D.shift_inner_tendsto w (Q t₀ y) hb)
  have hynorm : ‖Q t₀ y‖ = 0 := by simp [inner_self_eq_zero.mp hzero]
  have hnorm : Tendsto (fun _ : ℕ => ‖D.Q w‖) atTop (𝓝 ‖Q t₀ y‖) := by
    simpa only [D.U_norm] using hlimit.norm
  exact hw (norm_eq_zero.mp ((tendsto_nhds_unique tendsto_const_nhds hnorm).trans hynorm))

end IncomingData

/-- The concrete contractive evolution on \(L^2(\mathbb R)\) fails to factor
exactly through any reflexive intermediate space on every nontrivial interval. -/
theorem witness_no_reflexive_factorization {b : ℝ} (hb : 0 < b)
    (hreflexive : Function.Surjective (inclusionInDoubleDual 𝕜 Y))
    (J : Times b → L2R 𝕜 →L[𝕜] Y) (Q : Times b → Y →L[𝕜] L2R 𝕜)
    (hJ : ∀ x, Continuous (fun s => J s x)) (hQ : ∀ y, Continuous (fun t => Q t y)) :
    ¬ ∀ t s : Times b, s ≤ t → Q t ∘L J s = witness 𝕜 t s := by
  apply (witnessData 𝕜).no_reflexive_factorization hb (bump 𝕜) _ hreflexive J Q hJ hQ
  change QL 𝕜 (bump 𝕜) ≠ 0
  rw [QL_bump]
  exact bump_ne_zero 𝕜

end EvolutionDilation
