import Isoholonomic.Frames.IsoholonomicSpectrum
import Isoholonomic.Frames.IsoholonomicTimeChange
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Isoholonomic dimension gap: the Grassmannian length bound

Sönnerborn (arXiv 2404.05844v2, §4.2) proves that a closed curve of rank-`n` orthogonal
projections on `ℂ^N` with holonomy `Γ` has length at least `L(Γ)`, tight when `N ≥ 2n - k`
(`k` the number of unit eigenvalues of `Γ`), and leaves open whether `L(Γ)` is tight when
`N < 2n - k`. The theorem `isoholonomic_dimension_gap` below answers the question negatively
with an explicit margin, using the periodic-frame energy estimate:

`length² ≥ L(Γ)² + 4π² σ² / 9`, with `σ > 0 ↔ N < n + rank (1 - Γ)`.

The source's objects, on the unit interval (the source rescales to `τ = 1`):
* the curve `Q` of projections, continuously differentiable on `[0, 1]` (derivative `Q'`),
  closed in value, `Q 1 = Q 0`;
* the holonomy through a horizontal lift `F` (the source's eqs. 12-13, connection `Fᴴ F'`):
  `Q = F Fᴴ`, `Fᴴ F = 1`, `Fᴴ F' = 0`, and `holonomy F = (F 0)ᴴ (F 1)`; no existence or
  uniqueness of lifts is used, since the lift is part of the source's definition;
* the length for the metric `½ tr (Q'²)` (the source's eqs. 19 and 21).

The translation into the periodic class: a nearly constant-speed time change and a
plateau (`IsoholonomicTimeChange`), the gauge `X = F ∘ ψ · exp (s • 2πi P)` with the
unit-interval logarithm `P` of the holonomy (`IsoholonomicSpectrum`), periodization on the unit
circle, and the pointwise identity between the normal-motion integrand and `½ tr (Q'²)`. -/

namespace Isoholonomic.Frames.IsoholonomicBridge

open Matrix Set Filter Topology MeasureTheory CircleFrames IsoholonomicSpectrum
  IsoholonomicTimeChange
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-! ### The source's objects -/

/-- The holonomy of a horizontal lift, in the frame `F 0` (the source's eq. 13). -/
def holonomy (F : ℝ → Matrix ι κ ℂ) : Matrix κ κ ℂ := (F 0)ᴴ * F 1

/-- The length for the metric `½ tr (Q'²)` (the source's eqs. 19 and 21). -/
def length (Q' : ℝ → Matrix ι ι ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt ((1 / 2 : ℝ) * (Q' t * Q' t).trace.re)

/-- A continuously differentiable closed curve of projections with a horizontal lift. -/
structure HorizontalLoop (Q Q' : ℝ → Matrix ι ι ℂ) (F F' : ℝ → Matrix ι κ ℂ) : Prop where
  hasDeriv_Q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r s,
    HasDerivWithinAt (fun u => Q u r s) (Q' t r s) (Icc 0 1) t
  continuous_Q' : ∀ r s, ContinuousOn (fun t => Q' t r s) (Icc 0 1)
  hasDeriv_F : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r i,
    HasDerivWithinAt (fun u => F u r i) (F' t r i) (Icc 0 1) t
  lift : ∀ t ∈ Icc (0 : ℝ) 1, Q t = F t * (F t)ᴴ
  frame : ∀ t ∈ Icc (0 : ℝ) 1, (F t)ᴴ * F t = 1
  horizontal : ∀ t ∈ Icc (0 : ℝ) 1, (F t)ᴴ * F' t = 0
  closed : Q 1 = Q 0

/-! ### Entrywise calculus of matrix curves -/

section Calculus

variable {m n p : Type*} [Fintype n]

theorem hasDerivWithinAt_mul {A : ℝ → Matrix m n ℂ} {B : ℝ → Matrix n p ℂ}
    {A' : Matrix m n ℂ} {B' : Matrix n p ℂ} {S : Set ℝ} {t : ℝ}
    (hA : ∀ r i, HasDerivWithinAt (fun u => A u r i) (A' r i) S t)
    (hB : ∀ i k, HasDerivWithinAt (fun u => B u i k) (B' i k) S t) (r : m) (k : p) :
    HasDerivWithinAt (fun u => (A u * B u) r k) ((A' * B t + A t * B') r k) S t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun i _ => (hA r i).mul (hB i k)

theorem hasDerivAt_mul {A : ℝ → Matrix m n ℂ} {B : ℝ → Matrix n p ℂ}
    {A' : Matrix m n ℂ} {B' : Matrix n p ℂ} {t : ℝ}
    (hA : ∀ r i, HasDerivAt (fun u => A u r i) (A' r i) t)
    (hB : ∀ i k, HasDerivAt (fun u => B u i k) (B' i k) t) (r : m) (k : p) :
    HasDerivAt (fun u => (A u * B u) r k) ((A' * B t + A t * B') r k) t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hA r i).mul (hB i k)

omit [Fintype n] in
theorem hasDerivWithinAt_conjTranspose {A : ℝ → Matrix m n ℂ} {A' : Matrix m n ℂ}
    {S : Set ℝ} {t : ℝ} (hA : ∀ r i, HasDerivWithinAt (fun u => A u r i) (A' r i) S t)
    (i : n) (r : m) :
    HasDerivWithinAt (fun u => (A u)ᴴ i r) (A'ᴴ i r) S t := by
  simp only [Matrix.conjTranspose_apply]
  exact (hA r i).star

theorem continuous_mul_entry {A : ℝ → Matrix m n ℂ} {B : ℝ → Matrix n p ℂ}
    (hA : ∀ r i, Continuous fun u => A u r i) (hB : ∀ i k, Continuous fun u => B u i k)
    (r : m) (k : p) : Continuous fun u => (A u * B u) r k := by
  simp only [Matrix.mul_apply]
  exact continuous_finsetSum _ fun i _ => (hA r i).mul (hB i k)

end Calculus

/-! ### The pointwise identities -/

section Algebra

omit [DecidableEq κ] in
theorem trace_conjTranspose_mul_self_re (H : Matrix ι κ ℂ) :
    (Hᴴ * H).trace.re = ∑ i, ∑ r, ‖H r i‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, RCLike.star_def, Complex.conj_mul']
  norm_cast

omit [Fintype κ] [DecidableEq κ] in
theorem conjTranspose_eq_zero_of {F H : Matrix ι κ ℂ} (hH : Fᴴ * H = 0) : Hᴴ * F = 0 := by
  have h := congrArg Matrix.conjTranspose hH
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_zero] using h

/-- Half the trace of the squared projection velocity is the squared frame velocity. -/
theorem half_trace_sq (F H : Matrix ι κ ℂ) (hF : Fᴴ * F = 1) (hH : Fᴴ * H = 0) :
    ((H * Fᴴ + F * Hᴴ) * (H * Fᴴ + F * Hᴴ)).trace = 2 * (Hᴴ * H).trace := by
  have hH' := conjTranspose_eq_zero_of hH
  have t1 : (H * Fᴴ) * (H * Fᴴ) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ, hH, Matrix.zero_mul, Matrix.mul_zero]
  have t2 : (H * Fᴴ) * (F * Hᴴ) = H * Hᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ, hF, Matrix.one_mul]
  have t3 : (F * Hᴴ) * (H * Fᴴ) = F * (Hᴴ * H) * Fᴴ := by
    simp only [Matrix.mul_assoc]
  have t4 : (F * Hᴴ) * (F * Hᴴ) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Hᴴ, hH', Matrix.zero_mul, Matrix.mul_zero]
  have h3 : (F * (Hᴴ * H) * Fᴴ).trace = (Hᴴ * H).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hF, Matrix.one_mul]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, t1, t2, t3, t4, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_add, h3, Matrix.trace_mul_comm H]
  simp only [Matrix.trace_zero]
  ring

/-- The normal-motion integrand of a gauged frame is the squared horizontal velocity. -/
theorem integrand_trace [DecidableEq ι] (Z Z' : Matrix ι κ ℂ) (E A : Matrix κ κ ℂ) (hZ : Zᴴ * Z = 1)
    (hZ' : Zᴴ * Z' = 0) (hE2 : E * Eᴴ = 1) :
    ((Z' * E + Z * (E * A))ᴴ * (1 - (Z * E) * (Z * E)ᴴ) * (Z' * E + Z * (E * A))).trace =
      (Z'ᴴ * Z').trace := by
  have hZ'' := conjTranspose_eq_zero_of hZ'
  have hP : (Z * E) * (Z * E)ᴴ = Z * Zᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E, hE2, Matrix.one_mul]
  have hproj : (1 - Z * Zᴴ) * (Z' * E + Z * (E * A)) = Z' * E := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add]
    rw [Matrix.mul_assoc Z Zᴴ (Z' * E), ← Matrix.mul_assoc Zᴴ Z' E, hZ', Matrix.zero_mul,
      Matrix.mul_zero, Matrix.mul_assoc Z Zᴴ (Z * (E * A)), ← Matrix.mul_assoc Zᴴ Z, hZ,
      Matrix.one_mul]
    abel
  rw [hP, Matrix.mul_assoc _ (1 - Z * Zᴴ), hproj, Matrix.conjTranspose_add, Matrix.add_mul]
  have hz : (Z * (E * A))ᴴ * (Z' * E) = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Zᴴ, hZ', Matrix.zero_mul,
      Matrix.mul_zero]
  rw [hz, add_zero, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc, Matrix.mul_assoc, hE2, Matrix.mul_one]

end Algebra

/-! ### The circle curve of a closed matrix function -/

section Circle

/-- The circle curve whose lift on `[0, 1)` is a given continuous closed matrix function. -/
def circleCurve (f : ℝ → Matrix ι κ ℂ) (h0 : f 0 = f 1)
    (hc : ∀ r i, Continuous fun s => f s r i) : Curve ι κ := fun r i =>
  ⟨AddCircle.liftIco 1 0 (fun s => f s r i),
    AddCircle.liftIco_continuous (by simp [h0]) (hc r i).continuousOn⟩

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem circleCurve_apply (f : ℝ → Matrix ι κ ℂ) (h0 : f 0 = f 1)
    (hc : ∀ r i, Continuous fun s => f s r i) (r : ι) (i : κ) (t : ℝ) :
    circleCurve f h0 hc r i (t : UnitAddCircle) = f (Int.fract t) r i := by
  rw [← AddCircle.coe_fract]
  change AddCircle.liftIco 1 0 (fun s => f s r i) ((Int.fract t : ℝ) : UnitAddCircle) = _
  exact AddCircle.liftIco_coe_apply (p := (1 : ℝ)) (a := 0)
    ⟨Int.fract_nonneg t, by rw [zero_add]; exact Int.fract_lt_one t⟩

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem value_circleCurve (f : ℝ → Matrix ι κ ℂ) (h0 : f 0 = f 1)
    (hc : ∀ r i, Continuous fun s => f s r i) (t : ℝ) :
    value (circleCurve f h0 hc) (t : UnitAddCircle) = f (Int.fract t) := by
  ext r i
  exact circleCurve_apply f h0 hc r i t

end Circle

/-! ### The loop facts -/

section Loop

variable {Q Q' : ℝ → Matrix ι ι ℂ} {F F' : ℝ → Matrix ι κ ℂ}

theorem HorizontalLoop.deriv_Q_eq (hL : HorizontalLoop Q Q' F F') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Q' t = F' t * (F t)ᴴ + F t * (F' t)ᴴ := by
  ext r s
  have h1 := hasDerivWithinAt_mul (hL.hasDeriv_F t ht)
    (hasDerivWithinAt_conjTranspose (hL.hasDeriv_F t ht)) r s
  have h2 : HasDerivWithinAt (fun u => Q u r s) ((F' t * (F t)ᴴ + F t * (F' t)ᴴ) r s)
      (Icc 0 1) t :=
    h1.congr_of_mem (fun u hu => by rw [hL.lift u hu]) ht
  exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ (hL.hasDeriv_Q t ht r s) h2

theorem HorizontalLoop.deriv_F_eq (hL : HorizontalLoop Q Q' F F') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : F' t = Q' t * F t := by
  rw [hL.deriv_Q_eq ht, Matrix.add_mul, Matrix.mul_assoc, hL.frame t ht, Matrix.mul_one,
    Matrix.mul_assoc, conjTranspose_eq_zero_of (hL.horizontal t ht), Matrix.mul_zero, add_zero]

theorem HorizontalLoop.speed_eq (hL : HorizontalLoop Q Q' F F') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) * (Q' t * Q' t).trace.re = ((F' t)ᴴ * F' t).trace.re := by
  rw [hL.deriv_Q_eq ht, half_trace_sq _ _ (hL.frame t ht) (hL.horizontal t ht)]
  simp only [Complex.mul_re]
  norm_num
  ring

theorem HorizontalLoop.continuousOn_F (hL : HorizontalLoop Q Q' F F') (r : ι) (i : κ) :
    ContinuousOn (fun t => F t r i) (Icc 0 1) :=
  fun t ht => (hL.hasDeriv_F t ht r i).continuousWithinAt

theorem HorizontalLoop.continuousOn_F' (hL : HorizontalLoop Q Q' F F') (r : ι) (i : κ) :
    ContinuousOn (fun t => F' t r i) (Icc 0 1) := by
  have h : ContinuousOn (fun t => (Q' t * F t) r i) (Icc 0 1) := by
    simp only [Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun j _ =>
      (hL.continuous_Q' r j).mul (hL.continuousOn_F j i)
  exact h.congr fun t ht => by rw [hL.deriv_F_eq ht]

theorem HorizontalLoop.final_eq (hL : HorizontalLoop Q Q' F F') : F 1 = F 0 * holonomy F := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [holonomy, ← Matrix.mul_assoc, ← hL.lift 0 h0, ← hL.closed, hL.lift 1 h1,
    Matrix.mul_assoc, hL.frame 1 h1, Matrix.mul_one]

theorem HorizontalLoop.holonomy_mem_unitary (hL : HorizontalLoop Q Q' F F') :
    holonomy F ∈ unitary (Matrix κ κ ℂ) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, holonomy, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F 0), ← hL.lift 0 h0, ← hL.closed,
      hL.lift 1 h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hL.frame 1 h1, Matrix.one_mul,
      hL.frame 1 h1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F 1), ← hL.lift 1 h1, hL.closed,
      hL.lift 0 h0, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hL.frame 0 h0, Matrix.one_mul,
      hL.frame 0 h0]

end Loop

/-! ### The gauge factor -/

section Gauge

variable (P : Matrix κ κ ℂ)

/-- The gauge factor `exp (s • 2πi P)`. -/
def gauge (s : ℝ) : Matrix κ κ ℂ := NormedSpace.exp (s • ((2 * Real.pi * Complex.I : ℂ) • P))

theorem hasDerivAt_gauge (s : ℝ) (r i : κ) :
    HasDerivAt (fun u => gauge P u r i)
      ((gauge P s * ((2 * Real.pi * Complex.I : ℂ) • P)) r i) s := by
  have h := hasDerivAt_exp_smul_const ((2 * Real.pi * Complex.I : ℂ) • P) s
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h r) i

theorem gauge_unitary (hP : P.IsHermitian) (s : ℝ) :
    (gauge P s)ᴴ * gauge P s = 1 ∧ gauge P s * (gauge P s)ᴴ = 1 := by
  have hskew : s • ((2 * Real.pi * Complex.I : ℂ) • P) ∈ skewAdjoint (Matrix κ κ ℂ) := by
    rw [skewAdjoint.mem_iff, star_smul, star_smul, Matrix.star_eq_conjTranspose, hP.eq]
    simp only [star_trivial, RCLike.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I,
      map_ofNat]
    rw [show (2 * (Real.pi : ℂ) * -Complex.I) = -(2 * Real.pi * Complex.I) by ring, neg_smul,
      smul_neg]
  have hst : (s • ((2 * Real.pi * Complex.I : ℂ) • P))ᴴ =
      -(s • ((2 * Real.pi * Complex.I : ℂ) • P)) := by
    rw [← Matrix.star_eq_conjTranspose]; exact skewAdjoint.mem_iff.1 hskew
  set X := s • ((2 * Real.pi * Complex.I : ℂ) • P)
  rw [gauge, ← Matrix.exp_conjTranspose, hst]
  constructor
  · rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  · rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]

theorem gauge_add_one (s : ℝ) :
    gauge P (s + 1) = NormedSpace.exp ((2 * Real.pi * Complex.I : ℂ) • P) * gauge P s := by
  rw [gauge, gauge, add_smul, one_smul, add_comm,
    Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_right s)]

theorem gauge_zero : gauge P 0 = 1 := by
  rw [gauge, zero_smul, NormedSpace.exp_zero]

theorem exp_neg_mul_exp :
    NormedSpace.exp ((-(2 * Real.pi * Complex.I) : ℂ) • P) *
      NormedSpace.exp ((2 * Real.pi * Complex.I : ℂ) • P) = 1 := by
  rw [neg_smul, ← Matrix.exp_add_of_commute _ _
    (Commute.refl ((2 * Real.pi * Complex.I : ℂ) • P)).neg_left, neg_add_cancel,
    NormedSpace.exp_zero]

end Gauge


/-! ### The periodic frame and its energy -/

section Construction

/-- The clamp of the line onto the unit interval. -/
def clamp (t : ℝ) : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)

theorem clamp_mem (t : ℝ) : clamp t ∈ Icc (0 : ℝ) 1 := (Set.projIcc 0 1 zero_le_one t).2

theorem clamp_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp t = t := by
  simp [clamp, Set.projIcc_of_mem _ ht]

theorem continuous_clamp : Continuous clamp := continuous_subtype_val.comp continuous_projIcc

variable {Q Q' : ℝ → Matrix ι ι ℂ} {F F' : ℝ → Matrix ι κ ℂ}

/-- For every `δ ∈ (0, 1/8)`, a genuine periodic frame on the unit circle with the
constant connection `2πi P`, whose physical energy is at most `(length + δ)² / (1 - 4δ)`. -/
theorem HorizontalLoop.exists_circle_frame [DecidableEq ι] (hL : HorizontalLoop Q Q' F F')
    {P : Matrix κ κ ℂ} (hlog : IsUnitLog P (holonomy F)) {δ : ℝ} (hδ : 0 < δ)
    (hδ8 : δ < 1 / 8) :
    ∃ X G : Curve ι κ, IsDerivative X G ∧ (∀ s, (value X s)ᴴ * value X s = 1) ∧
      (∀ s, (value X s)ᴴ * value G s = (2 * Real.pi * Complex.I : ℂ) • P) ∧
      (FrameEnergy.energy X G).trace.re ≤ (length Q' + δ) ^ 2 / (1 - 4 * δ) := by
  have hPh : P.IsHermitian := hlog.1.isHermitian
  -- the squared speed, extended to the line
  set sp : ℝ → ℝ := fun t => ((F' (clamp t))ᴴ * F' (clamp t)).trace.re with hsp
  have hF'c : ∀ r i, Continuous fun t => F' (clamp t) r i := fun r i =>
    (hL.continuousOn_F' r i).comp_continuous continuous_clamp clamp_mem
  have hspe : sp = fun t => ∑ i, ∑ r, ‖F' (clamp t) r i‖ ^ 2 :=
    funext fun t => trace_conjTranspose_mul_self_re _
  have hspc : Continuous sp := by
    rw [hspe]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun r _ =>
      ((hF'c r i).norm).pow 2
  have hsp0 : ∀ t, 0 ≤ sp t := fun t => by rw [hspe]; positivity
  have hlen : ∫ t in (0 : ℝ)..1, Real.sqrt (sp t) = length Q' := by
    unfold length
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [hsp, clamp_of_mem ht, hL.speed_eq ht]
  obtain ⟨φ, φ', hφ, hφ'c, hφm, hφ0, hφ1, hφb⟩ := time_change sp hspc hsp0 hδ
  obtain ⟨χ, χ', hχ, hχ'c, -, hχr, hχl, hχu, hχint⟩ := plateau hδ (by linarith)
  rw [hlen] at hφb
  -- the composite time change
  set ψ : ℝ → ℝ := fun s => φ (χ s) with hψdef
  set ψ' : ℝ → ℝ := fun s => φ' (χ s) * χ' s with hψ'def
  have hψ : ∀ s, HasDerivAt ψ (ψ' s) s := fun s => (hφ (χ s)).comp s (hχ s)
  have hψmem : ∀ s, ψ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨hφ0 ▸ hφm (hχr s).1, hφ1 ▸ hφm (hχr s).2⟩
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun s => (hχ s).continuousAt
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun s => (hψ s).continuousAt
  have hψ'c : Continuous ψ' := (hφ'c.comp hχc).mul hχ'c
  -- the reparametrized horizontal frame
  set Z : ℝ → Matrix ι κ ℂ := fun s => F (ψ s) with hZdef
  set Z' : ℝ → Matrix ι κ ℂ := fun s => ψ' s • F' (ψ s) with hZ'def
  have hZ : ∀ s r i, HasDerivAt (fun u => Z u r i) (Z' s r i) s := fun s r i =>
    (hL.hasDeriv_F (ψ s) (hψmem s) r i).scomp_hasDerivAt s (hψ s) hψmem
  have hZframe : ∀ s, (Z s)ᴴ * Z s = 1 := fun s => hL.frame _ (hψmem s)
  have hZhor : ∀ s, (Z s)ᴴ * Z' s = 0 := fun s => by
    simp only [hZdef, hZ'def]
    rw [Matrix.mul_smul, hL.horizontal _ (hψmem s), smul_zero]
  have hZl : ∀ s ≤ δ, Z s = F 0 ∧ Z' s = 0 := fun s hs => by
    obtain ⟨h1, h2⟩ := hχl s hs
    refine ⟨by simp only [hZdef, hψdef, h1, hφ0], ?_⟩
    simp only [hZ'def, hψ'def, h2, mul_zero, zero_smul]
  have hZu : ∀ s, 1 - δ ≤ s → Z s = F 1 ∧ Z' s = 0 := fun s hs => by
    obtain ⟨h1, h2⟩ := hχu s hs
    refine ⟨by simp only [hZdef, hψdef, h1, hφ1], ?_⟩
    simp only [hZ'def, hψ'def, h2, mul_zero, zero_smul]
  have hZc : ∀ r i, Continuous fun s => Z s r i := fun r i =>
    continuous_iff_continuousAt.2 fun s => (hZ s r i).continuousAt
  have hZ'c : ∀ r i, Continuous fun s => Z' s r i := fun r i =>
    hψ'c.smul ((hL.continuousOn_F' r i).comp_continuous hψc hψmem)
  -- the gauge
  set A : Matrix κ κ ℂ := (2 * Real.pi * Complex.I : ℂ) • P with hA
  have hE : ∀ s r i, HasDerivAt (fun u => gauge P u r i) ((gauge P s * A) r i) s :=
    fun s r i => hasDerivAt_gauge P s r i
  have hEc : ∀ r i, Continuous fun s => gauge P s r i := fun r i =>
    continuous_iff_continuousAt.2 fun s => (hE s r i).continuousAt
  have hEAc : ∀ r i, Continuous fun s => (gauge P s * A) r i :=
    continuous_mul_entry hEc fun _ _ => continuous_const
  set Xt : ℝ → Matrix ι κ ℂ := fun s => Z s * gauge P s with hXtdef
  set Xt' : ℝ → Matrix ι κ ℂ := fun s => Z' s * gauge P s + Z s * (gauge P s * A)
    with hXt'def
  have hX : ∀ s r i, HasDerivAt (fun u => Xt u r i) (Xt' s r i) s := fun s r i =>
    hasDerivAt_mul (hZ s) (hE s) r i
  have hXc : ∀ r i, Continuous fun s => Xt s r i := fun r i =>
    continuous_iff_continuousAt.2 fun s => (hX s r i).continuousAt
  have hX'c : ∀ r i, Continuous fun s => Xt' s r i := fun r i => by
    simp only [hXt'def, Matrix.add_apply]
    exact (continuous_mul_entry hZ'c hEc r i).add (continuous_mul_entry hZc hEAc r i)
  -- closing up after one period
  have hΓ : holonomy F * NormedSpace.exp A = 1 := by
    rw [← hlog.2.2]; exact exp_neg_mul_exp P
  have hper : ∀ s ∈ Ioo (-δ) δ, Xt (s + 1) = Xt s := by
    intro s hs
    have h1 := (hZu (s + 1) (by linarith [hs.1])).1
    have h0 := (hZl s hs.2.le).1
    simp only [hXtdef]
    rw [h1, h0, gauge_add_one, hL.final_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (holonomy F),
      ← hA, hΓ, Matrix.one_mul]
  have hper_e : ∀ r i, ∀ s ∈ Ioo (-δ) δ, Xt (s + 1) r i = Xt s r i := fun r i s hs => by
    rw [hper s hs]
  have hrep : ∀ r i, ∀ s ∈ Ioo (-δ) δ, Xt' (s + 1) r i = Xt' s r i := fun r i =>
    deriv_repeats (fun s => hX s r i) (hper_e r i)
  have h0mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have h0X : Xt 0 = Xt 1 := by have h := hper 0 h0mem; rw [zero_add] at h; exact h.symm
  have h0X' : Xt' 0 = Xt' 1 := by
    ext r i; have h := hrep r i 0 h0mem; rw [zero_add] at h; exact h.symm
  -- the circle curves
  set X := circleCurve Xt h0X hXc
  set G := circleCurve Xt' h0X' hX'c
  have hvX : ∀ t : ℝ, value X (t : UnitAddCircle) = Xt (Int.fract t) := value_circleCurve _ _ _
  have hvG : ∀ t : ℝ, value G (t : UnitAddCircle) = Xt' (Int.fract t) :=
    value_circleCurve _ _ _
  have hframe : ∀ s, (Xt s)ᴴ * Xt s = 1 := fun s => by
    simp only [hXtdef]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Z s)ᴴ, hZframe,
      Matrix.one_mul, (gauge_unitary P hPh s).1]
  have hconn : ∀ s, (Xt s)ᴴ * Xt' s = A := fun s => by
    simp only [hXtdef, hXt'def]
    rw [Matrix.conjTranspose_mul, Matrix.mul_add]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Z s)ᴴ (Z' s), hZhor, Matrix.zero_mul, Matrix.mul_zero, zero_add,
      ← Matrix.mul_assoc (Z s)ᴴ (Z s), hZframe, Matrix.one_mul, ← Matrix.mul_assoc,
      (gauge_unitary P hPh s).1, Matrix.one_mul]
  refine ⟨X, G, ?_, ?_, ?_, ?_⟩
  · intro r i s
    have hfun : (fun t : ℝ => X r i t) = fun t => Xt (Int.fract t) r i :=
      funext fun t => circleCurve_apply _ _ _ r i t
    rw [hfun, circleCurve_apply]
    exact hasDerivAt_fract_comp hδ (fun s => hX s r i) (hper_e r i) s
  · intro x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (hvX t).symm ▸ hframe _
  · intro x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [show (QuotientAddGroup.mk t : UnitAddCircle) = (t : UnitAddCircle) from rfl, hvX, hvG]
    exact hconn _
  · -- the energy bound
    set e : UnitAddCircle → ℝ := fun x =>
      ((value G x)ᴴ * (1 - value X x * (value X x)ᴴ) * value G x).trace.re with hedef
    have hcX : Continuous (value X) :=
      continuous_pi fun r => continuous_pi fun i => (X r i).continuous
    have hcG : Continuous (value G) :=
      continuous_pi fun r => continuous_pi fun i => (G r i).continuous
    have hint : Continuous fun x =>
        (value G x)ᴴ * (1 - value X x * (value X x)ᴴ) * value G x :=
      (hcG.matrix_conjTranspose.matrix_mul
        (continuous_const.sub (hcX.matrix_mul hcX.matrix_conjTranspose))).matrix_mul hcG
    have hec : Continuous e := Complex.continuous_re.comp hint.matrix_trace
    have hi : ∀ i, Integrable (fun x =>
        ((value G x)ᴴ * (1 - value X x * (value X x)ᴴ) * value G x : Matrix κ κ ℂ) i i)
        AddCircle.haarAddCircle :=
      fun i => (hint.matrix_elem i i).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have henergy : (FrameEnergy.energy X G).trace.re = ∫ x, e x ∂AddCircle.haarAddCircle := by
      have h1 : (FrameEnergy.energy X G).trace = ∫ x,
          ((value G x)ᴴ * (1 - value X x * (value X x)ᴴ) * value G x).trace
            ∂AddCircle.haarAddCircle := by
        simp only [Matrix.trace, Matrix.diag]
        rw [integral_finsetSum _ fun i _ => hi i]
        rfl
      have htr : Integrable (fun x =>
          ((value G x)ᴴ * (1 - value X x * (value X x)ᴴ) * value G x).trace)
          AddCircle.haarAddCircle :=
        hint.matrix_trace.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [h1, hedef]
      exact (integral_re htr).symm
    have hhaar : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
    rw [henergy, hhaar, ← UnitAddCircle.intervalIntegral_preimage 0 e, zero_add]
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1, e t ≤ (length Q' + δ) ^ 2 * χ' t ^ 2 := by
      intro t ht
      have hχs : χ' (Int.fract t) = χ' t := by
        rcases eq_or_lt_of_le ht.2 with h | h
        · rw [h, Int.fract_one, (hχl 0 hδ.le).2, (hχu 1 (by linarith)).2]
        · rw [Int.fract_eq_self.2 ⟨ht.1, h⟩]
      set s := Int.fract t
      have he : e t = ψ' s ^ 2 * sp (ψ s) := by
        simp only [hedef]
        rw [hvX, hvG]
        simp only [hXtdef, hXt'def]
        rw [integrand_trace (Z s) (Z' s) (gauge P s) A (hZframe s) (hZhor s)
          (gauge_unitary P hPh s).2]
        simp only [hZ'def, hsp, clamp_of_mem (hψmem s), Matrix.conjTranspose_smul, star_trivial,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, Complex.real_smul,
          Complex.re_ofReal_mul]
        ring
      rw [he, ← hχs]
      have hb := hφb (χ s)
      calc ψ' s ^ 2 * sp (ψ s) = χ' s ^ 2 * (φ' (χ s) ^ 2 * sp (φ (χ s))) := by
            simp only [hψ'def, hψdef]; ring
        _ ≤ χ' s ^ 2 * (length Q' + δ) ^ 2 := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
        _ = (length Q' + δ) ^ 2 * χ' s ^ 2 := by ring
    calc ∫ t in (0 : ℝ)..1, e t ≤ ∫ t in (0 : ℝ)..1, (length Q' + δ) ^ 2 * χ' t ^ 2 :=
          intervalIntegral.integral_mono_on zero_le_one
            ((hec.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1)
            ((continuous_const.mul (hχ'c.pow 2)).intervalIntegrable 0 1) hpt
      _ = (length Q' + δ) ^ 2 * ∫ t in (0 : ℝ)..1, χ' t ^ 2 :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (length Q' + δ) ^ 2 * (1 / (1 - 4 * δ)) :=
          mul_le_mul_of_nonneg_left hχint (sq_nonneg _)
      _ = (length Q' + δ) ^ 2 / (1 - 4 * δ) := by ring

/-- A bound holding up to `(L + δ)² / (1 - 4δ)` for every small `δ > 0` holds up to `L²`. -/
theorem le_sq_of_forall_small {c L : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 8 → c ≤ (L + δ) ^ 2 / (1 - 4 * δ)) : c ≤ L ^ 2 := by
  have hc : ContinuousAt (fun δ : ℝ => (L + δ) ^ 2 / (1 - 4 * δ)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have ht := hc.tendsto
  simp only [add_zero, mul_zero, sub_zero, div_one] at ht
  refine ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) ht) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with δ hδ
  exact h δ hδ.1 hδ.2

/-- **The isoholonomic dimension gap**, for every unit-interval logarithm `P` of the holonomy:
the squared length of every continuously differentiable closed curve of projections with a
horizontal lift exceeds the source's squared bound by the dimension penalty. -/
theorem isoholonomic_dimension_gap_of_log (hL : HorizontalLoop Q Q' F F') {P : Matrix κ κ ℂ}
    (hlog : IsUnitLog P (holonomy F)) :
    isoBoundSq (holonomy F) + 4 * Real.pi ^ 2 *
        (MatrixRankShortage.excludedEigenvalue (BinaryDimensionGram.target P)
          (BinaryDimensionGram.target_hermitian P hlog.1.isHermitian) (Fintype.card ι)) ^ 2 / 9
        ≤ length Q' ^ 2 ∧
    isoBoundSq (holonomy F) + 4 * Real.pi ^ 2 *
        ((Real.sqrt (2 + 6 * MatrixRankShortage.excludedEigenvalue (BinaryDimensionGram.target P)
          (BinaryDimensionGram.target_hermitian P hlog.1.isHermitian) (Fintype.card ι)) -
            Real.sqrt 2) / 3) ^ 2
        ≤ length Q' ^ 2 := by
  classical
  have hPh : P.IsHermitian := hlog.1.isHermitian
  set σ := MatrixRankShortage.excludedEigenvalue (BinaryDimensionGram.target P)
    (BinaryDimensionGram.target_hermitian P hPh) (Fintype.card ι)
  have hiso := isoBoundSq_eq hlog
  obtain ⟨hs0, hs1⟩ := BinaryDimensionGram.excluded_bounds P hlog.1 hlog.2.1 (Fintype.card ι)
  have key : ∀ δ : ℝ, 0 < δ → δ < 1 / 8 →
      4 * Real.pi ^ 2 * ((P - P * P).trace.re + σ ^ 2 / 9) ≤
        (length Q' + δ) ^ 2 / (1 - 4 * δ) ∧
      4 * Real.pi ^ 2 * ((P - P * P).trace.re + ((Real.sqrt (2 + 6 * σ) - Real.sqrt 2) / 3) ^ 2)
        ≤ (length Q' + δ) ^ 2 / (1 - 4 * δ) := by
    intro δ hδ hδ8
    obtain ⟨X, G, hd, hn, hc, hE⟩ := hL.exists_circle_frame hlog hδ hδ8
    have hfe := DimensionPenalty.frame_excess_estimate P hPh X G hd hn hc
    dsimp only at hfe
    obtain ⟨he0, hb, heq⟩ := hfe
    simp only [MatrixTracePairing.tr_apply] at heq
    have h1 := DimensionPenalty.scalar_penalty hs0 hs1 he0 hb
    have h2 := DimensionPenalty.sharp_scalar_penalty hs0 he0 hb
    have hpos : (0 : ℝ) ≤ 4 * Real.pi ^ 2 := by positivity
    rw [heq] at hE
    constructor
    · refine le_trans ?_ hE
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) hpos
    · refine le_trans ?_ hE
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) hpos
  rw [hiso]
  constructor
  · refine le_sq_of_forall_small fun δ hδ hδ8 => ?_
    have h := (key δ hδ hδ8).1
    linarith
  · refine le_sq_of_forall_small fun δ hδ hδ8 => ?_
    have h := (key δ hδ hδ8).2
    linarith

/-- **The isoholonomic dimension gap** (the source's question, arXiv 2404.05844v2, §4.2): for
every continuously differentiable closed curve `Q` of projections on `ℂ^N` with a horizontal
lift `F` and holonomy `Γ = (F 0)ᴴ F 1`, `length² ≥ L(Γ)² + 4π² σ² / 9` and the sharper
`length² ≥ L(Γ)² + 4π² ((√(2 + 6σ) - √2) / 3)²`, where `σ = sigma Γ N` is positive exactly when
`N < n + rank (1 - Γ)` (`sigma_pos_iff`). -/
theorem isoholonomic_dimension_gap (Q Q' : ℝ → Matrix ι ι ℂ) (F F' : ℝ → Matrix ι κ ℂ)
    (hQ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r s,
      HasDerivWithinAt (fun u => Q u r s) (Q' t r s) (Icc 0 1) t)
    (hQ' : ∀ r s, ContinuousOn (fun t => Q' t r s) (Icc 0 1))
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r i,
      HasDerivWithinAt (fun u => F u r i) (F' t r i) (Icc 0 1) t)
    (hlift : ∀ t ∈ Icc (0 : ℝ) 1, Q t = F t * (F t)ᴴ)
    (hframe : ∀ t ∈ Icc (0 : ℝ) 1, (F t)ᴴ * F t = 1)
    (hhor : ∀ t ∈ Icc (0 : ℝ) 1, (F t)ᴴ * F' t = 0)
    (hclosed : Q 1 = Q 0) :
    isoBoundSq (holonomy F) + 4 * Real.pi ^ 2 * sigma (holonomy F) (Fintype.card ι) ^ 2 / 9
        ≤ length Q' ^ 2 ∧
    isoBoundSq (holonomy F) + 4 * Real.pi ^ 2 *
        ((Real.sqrt (2 + 6 * sigma (holonomy F) (Fintype.card ι)) - Real.sqrt 2) / 3) ^ 2
        ≤ length Q' ^ 2 := by
  classical
  have hL : HorizontalLoop Q Q' F F' := ⟨hQ, hQ', hF, hlift, hframe, hhor, hclosed⟩
  exact isoholonomic_dimension_gap_of_log hL
    (spectralLog_isUnitLog _ hL.holonomy_mem_unitary)

/-- The source's threshold for the holonomy of a horizontal loop. -/
theorem HorizontalLoop.sigma_pos_iff (hL : HorizontalLoop Q Q' F F') :
    0 < sigma (holonomy F) (Fintype.card ι) ↔
      Fintype.card ι < Fintype.card κ + (1 - holonomy F).rank :=
  IsoholonomicSpectrum.sigma_pos_iff _ hL.holonomy_mem_unitary _

end Construction

end

end Isoholonomic.Frames.IsoholonomicBridge
