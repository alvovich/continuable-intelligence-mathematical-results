import QuantumOutputControl.MeshGramian
import QuantumOutputControl.FixedCellReachability

/-! # Certificates for the constants of Theorem 1

The remarks of the note around Proposition 2:

* the scalar constant `1/12` is attained by an affine function of slope `L` on one cell;
* a lower eigenvalue bound `g₀` of the continuous Gramian gives `w = g₀ - Σ L_j² h_I³ / 12`;
* a symmetric approximation `Ĝ` with `‖G_cell - Ĝ‖ ≤ ε` gives `w = λ_min(Ĝ) - ε`;
* upper bounds on the row norms in (2) suffice for the radius of Theorem 1, and a certified
  `‖k̄_{Ij}‖ ≤ M_{Ij}` gives the row bound `M_{Ij} / w`. -/

namespace QuantumOutputControl

open MeasureTheory Set Matrix intervalIntegral WithLp
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

/-! ### The scalar constant `1/12` is attained -/

/-- An affine function of slope `L ≥ 0` is `L`-Lipschitz, and its cell variance equals
`L² h³ / 12`: equality in `cell_variance_mesh_bound`. -/
theorem affine_cell_variance_eq (a b L c : ℝ) (hab : a < b) (hL : 0 ≤ L) :
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |L * (s - c) - L * (t - c)| ≤ L * |s - t|) ∧
    (∫ t in a..b, (L * (t - c)) ^ 2) - (b - a) * (cellAverage (fun t => L * (t - c)) a b) ^ 2 =
      L ^ 2 * (b - a) ^ 3 / 12 := by
  refine ⟨fun s _ t _ => ?_, ?_⟩
  · rw [show L * (s - c) - L * (t - c) = L * (s - t) by ring, abs_mul, abs_of_nonneg hL]
  have hf : Continuous fun t : ℝ => L * (t - c) := by fun_prop
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have havg : cellAverage (fun t => L * (t - c)) a b = L * ((a + b) / 2 - c) := by
    unfold cellAverage
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      intervalIntegrable_id (continuous_const.intervalIntegrable _ _), integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  rw [cell_variance_identity _ a b hab hf, havg]
  calc (∫ t in a..b, (L * (t - c) - L * ((a + b) / 2 - c)) ^ 2)
      = ∫ t in a..b, L ^ 2 * (t - (a + b) / 2) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t _
        ring
    _ = L ^ 2 * (b - a) ^ 3 / 12 := by
        rw [intervalIntegral.integral_const_mul, midpoint_square_integral]
        ring

/-! ### Quadratic forms and the operator norm -/

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The quadratic form of a real matrix is bounded by its `L²` operator norm. -/
theorem abs_quadratic_le_opNorm (A : Matrix m m ℝ) (x : m → ℝ) :
    |x ⬝ᵥ (A *ᵥ x)| ≤ ‖A‖ * ‖(toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 := by
  have hA : ‖(toLp 2 (A *ᵥ x) : EuclideanSpace ℝ m)‖ ≤
      ‖A‖ * ‖(toLp 2 x : EuclideanSpace ℝ m)‖ := by
    simpa using Matrix.l2_opNorm_mulVec A (toLp 2 x : EuclideanSpace ℝ m)
  rw [dot_as_inner]
  calc |inner ℝ (toLp 2 x : EuclideanSpace ℝ m) (toLp 2 (A *ᵥ x))|
      ≤ ‖(toLp 2 x : EuclideanSpace ℝ m)‖ * ‖(toLp 2 (A *ᵥ x) : EuclideanSpace ℝ m)‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖(toLp 2 x : EuclideanSpace ℝ m)‖ * (‖A‖ * ‖(toLp 2 x : EuclideanSpace ℝ m)‖) :=
        mul_le_mul_of_nonneg_left hA (norm_nonneg _)
    _ = ‖A‖ * ‖(toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 := by ring

/-- A quadratic lower bound survives a perturbation of operator norm at most `ε`. -/
theorem quadratic_lower_of_opNorm_sub {A B : Matrix m m ℝ} {a ε : ℝ}
    (hB : ∀ x : m → ℝ, a * ‖(toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 ≤ x ⬝ᵥ (B *ᵥ x))
    (hAB : ‖B - A‖ ≤ ε) :
    ∀ x : m → ℝ, (a - ε) * ‖(toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 ≤ x ⬝ᵥ (A *ᵥ x) := by
  intro x
  have h1 := hB x
  have h2 := abs_quadratic_le_opNorm (B - A) x
  have h3 : x ⬝ᵥ ((B - A) *ᵥ x) = x ⬝ᵥ (B *ᵥ x) - x ⬝ᵥ (A *ᵥ x) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  have h4 : ‖B - A‖ * ‖(toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 ≤
      ε * ‖(toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hAB (sq_nonneg _)
  rw [h3] at h2
  nlinarith [le_abs_self (x ⬝ᵥ (B *ᵥ x) - x ⬝ᵥ (A *ᵥ x))]

/-! ### The cell Gramian from the continuous Gramian -/

variable {ι j : Type*} [Fintype ι] [Fintype j]

omit [DecidableEq m] in
/-- The vector cell Gramian of Proposition 2 is the Gramian of the cell matrix built from the
cell averages, the matrix of Theorem 1. -/
theorem cellKernelGramian_eq_gramian {T : ℝ} (G : ControlGrid ι T)
    (K : j → ℝ → EuclideanSpace ℝ m) :
    cellKernelGramian G K = gramian (cellMatrix (fun p : ι × j => G.length p.1)
      (fun l p => (vectorCellAverage G K p).ofLp l)) := by
  ext a b
  simp only [cellKernelGramian, Matrix.sum_apply, Matrix.smul_apply, kernelOuter,
    Matrix.vecMulVec_apply, smul_eq_mul]
  refine Eq.trans ?_ (cell_gramian_entry (fun p : ι × j => G.length p.1) _
    (fun p => (G.length_pos p.1).le) a b).symm
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- **A lower bound from the continuous Gramian.** If the selected continuous Gramian satisfies
`G ⪰ g₀ I`, then the cell Gramian of Theorem 1 satisfies `G_cell ⪰ w I` with
`w = g₀ - Σ_{I,j} L_j² h_I³ / 12`. -/
theorem cell_gramian_lower_of_continuous {T : ℝ} (G : ControlGrid ι T) (hT : 0 ≤ T)
    (K : j → ℝ → EuclideanSpace ℝ m) (hK : ∀ k, Continuous (K k)) (L : j → ℝ)
    (hL : ∀ k, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖K k s - K k t‖ ≤ L k * |s - t|) {g₀ : ℝ}
    (hg₀ : ∀ x : m → ℝ, g₀ * ‖(toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 ≤
      x ⬝ᵥ (continuousKernelGramian T K *ᵥ x)) :
    ∀ x : m → ℝ,
      (g₀ - ∑ p : ι × j, L p.2 ^ 2 * G.length p.1 ^ 3 / 12) *
          ‖(toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 ≤
        x ⬝ᵥ (gramian (cellMatrix (fun p : ι × j => G.length p.1)
          (fun l p => (vectorCellAverage G K p).ofLp l)) *ᵥ x) := by
  rw [← cellKernelGramian_eq_gramian]
  exact quadratic_lower_of_opNorm_sub hg₀ (cell_gramian_variance_norm_bound G hT K hK L hL)

/-! ### A certified symmetric approximation -/

/-- The least Rayleigh quotient of a real square matrix. For a symmetric matrix it is the least
eigenvalue (`lambdaMin_hasEigenvalue`, `lambdaMin_le_of_hasEigenvalue`). -/
def lambdaMin (A : Matrix m m ℝ) : ℝ :=
  ⨅ x : {x : EuclideanSpace ℝ m // x ≠ 0},
    RCLike.re (inner ℝ (toEuclideanLin A (x : EuclideanSpace ℝ m)) (x : EuclideanSpace ℝ m)) /
      ‖(x : EuclideanSpace ℝ m)‖ ^ 2

theorem rayleigh_eq_quadratic (A : Matrix m m ℝ) (x : EuclideanSpace ℝ m) :
    RCLike.re (inner ℝ (toEuclideanLin A x) x) = x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
  rw [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct]
  rfl

theorem rayleigh_bddBelow (A : Matrix m m ℝ) :
    BddBelow (Set.range fun x : {x : EuclideanSpace ℝ m // x ≠ 0} =>
      RCLike.re (inner ℝ (toEuclideanLin A (x : EuclideanSpace ℝ m)) (x : EuclideanSpace ℝ m)) /
        ‖(x : EuclideanSpace ℝ m)‖ ^ 2) := by
  refine ⟨-‖A‖, ?_⟩
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  have h := abs_quadratic_le_opNorm A x.ofLp
  rw [toLp_ofLp] at h
  dsimp only
  rw [rayleigh_eq_quadratic, le_div_iff₀ hpos]
  nlinarith [neg_abs_le (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp))]

/-- `λ_min(A) ‖x‖² ≤ xᵀ A x`. -/
theorem lambdaMin_mul_le (A : Matrix m m ℝ) (x : m → ℝ) :
    lambdaMin A * ‖(toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 ≤ x ⬝ᵥ (A *ᵥ x) := by
  by_cases hx : (toLp 2 x : EuclideanSpace ℝ m) = 0
  · have hx0 : x = 0 := by simpa using congrArg ofLp hx
    simp [hx0]
  have hpos : 0 < ‖(toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 := by positivity
  have h := ciInf_le (rayleigh_bddBelow A) ⟨toLp 2 x, hx⟩
  dsimp only at h
  rw [rayleigh_eq_quadratic, ofLp_toLp, le_div_iff₀ hpos] at h
  exact h

/-- For a symmetric matrix on a nonzero space, `λ_min` is an eigenvalue. -/
theorem lambdaMin_hasEigenvalue [Nonempty m] {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    Module.End.HasEigenvalue (toEuclideanLin A) (lambdaMin A) := by
  have hS : (toEuclideanLin A).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  exact hS.hasEigenvalue_iInf_of_finiteDimensional

/-- `λ_min` lies below every eigenvalue. -/
theorem lambdaMin_le_of_hasEigenvalue {A : Matrix m m ℝ} {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (toEuclideanLin A) μ) : lambdaMin A ≤ μ := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hpos : 0 < ‖v‖ ^ 2 := by have := hv.2; positivity
  have h := ciInf_le (rayleigh_bddBelow A) ⟨v, hv.2⟩
  have hTv : toEuclideanLin A v = μ • v := Module.End.mem_eigenspace_iff.mp hv.1
  have key : RCLike.re (inner ℝ (toEuclideanLin A v) v) / ‖v‖ ^ 2 = μ := by
    rw [hTv, real_inner_smul_left, real_inner_self_eq_norm_sq, RCLike.re_to_real,
      mul_div_assoc, div_self hpos.ne', mul_one]
  dsimp only at h
  rw [key] at h
  exact h

/-- **A certified symmetric approximation.** If `Ĝ` is symmetric and
`‖G_cell - Ĝ‖_op ≤ ε`, then `G_cell ⪰ (λ_min(Ĝ) - ε) I`. -/
theorem lower_bound_of_symmetric_approximation {Gc Ghat : Matrix m m ℝ} {ε : ℝ}
    (hε : ‖Gc - Ghat‖ ≤ ε) :
    ∀ x : m → ℝ, (lambdaMin Ghat - ε) * ‖(toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 ≤
      x ⬝ᵥ (Gc *ᵥ x) := by
  have hε' : ‖Ghat - Gc‖ ≤ ε := by rwa [norm_sub_rev]
  exact quadratic_lower_of_opNorm_sub (lambdaMin_mul_le Ghat) hε'

/-! ### Row bounds -/

variable {p : Type*} [Fintype p]

/-- Under `G ⪰ w I`, `‖G⁻¹ v‖ ≤ ‖v‖ / w`. -/
theorem norm_inv_gramian_mulVec_le (K : Matrix m p ℝ) {w : ℝ} (hw : 0 < w)
    (hG : ∀ x : m → ℝ, w * ‖(toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 ≤ x ⬝ᵥ (gramian K *ᵥ x))
    (v : m → ℝ) :
    ‖(toLp 2 ((gramian K)⁻¹ *ᵥ v) : EuclideanSpace ℝ m)‖ ≤
      ‖(toLp 2 v : EuclideanSpace ℝ m)‖ / w := by
  have hdet := gramian_det_unit_of_lower_bound K w hw hG
  set x := (gramian K)⁻¹ *ᵥ v with hxdef
  have hGx : gramian K *ᵥ x = v := by
    rw [hxdef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h1 := hG x
  rw [hGx, dot_as_inner] at h1
  have h2 := real_inner_le_norm (toLp 2 x : EuclideanSpace ℝ m) (toLp 2 v)
  rw [le_div_iff₀ hw]
  by_cases hx : ‖(toLp 2 x : EuclideanSpace ℝ m)‖ = 0
  · rw [hx, zero_mul]
    exact norm_nonneg _
  have hxpos : 0 < ‖(toLp 2 x : EuclideanSpace ℝ m)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
  nlinarith

/-- A certified bound `‖k̄_c‖ ≤ M_c` gives the row bound `M_c / w`. -/
theorem cellAmplitudeRowNorm_le (K : Matrix m p ℝ) (avg : m → p → ℝ) {w : ℝ} (hw : 0 < w)
    (hG : ∀ x : m → ℝ, w * ‖(toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 ≤ x ⬝ᵥ (gramian K *ᵥ x))
    (M : p → ℝ) (hM : ∀ c, ‖(toLp 2 fun l => avg l c : EuclideanSpace ℝ m)‖ ≤ M c) (c : p) :
    cellAmplitudeRowNorm K avg c ≤ M c / w :=
  (norm_inv_gramian_mulVec_le K hw hG _).trans (div_le_div_of_nonneg_right (hM c) hw.le)

variable {n : Type*} [Fintype n] [DecidableEq n]

set_option backward.isDefEq.respectTransparency false in
/-- **Upper bounds on the row norms suffice.** Theorem 1 for the actual trajectories, with the
cap `r ≤ b_*` replaced by `r ρ_c ≤ b_c` for any upper bounds `ρ_c` of the row norms in (2). -/
theorem physical_cell_box_reachable_of_row_bounds
    {T : ℝ} (hT : 0 ≤ T) (G : ControlGrid ι T)
    (B : j → Matrix n n ℂ) (hB : ∀ k, (B k)ᴴ = B k)
    {A : ℝ → Matrix n n ℂ} (hA : IntervalIntegrable A volume 0 T)
    (hAskew : ∀ᵐ t, t ∈ Icc 0 T → (A t)ᴴ = -A t) (U : FundamentalSolution A 0 T)
    (ψ : EuclideanSpace ℂ n) (hψ : ‖ψ‖ = 1) (O : m → Matrix n n ℂ)
    (cap : ι × j → ℝ) {w r : ℝ} (hw : 0 < w) (hr : 0 ≤ r)
    (hG : ∀ x : m → ℝ, w * ‖(toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 ≤
      x ⬝ᵥ (gramian (cellMatrix (fun p ↦ G.length p.1) (terminalCellAverage U G ψ O B)) *ᵥ x))
    (ρ : ι × j → ℝ)
    (hρ : ∀ q, cellAmplitudeRowNorm
      (cellMatrix (fun p ↦ G.length p.1) (terminalCellAverage U G ψ O B))
      (terminalCellAverage U G ψ O B) q ≤ ρ q)
    (hrow : ∀ q, r * ρ q ≤ cap q)
    (y : EuclideanSpace ℝ m) (hy : ‖y‖ ≤ r - cellRemainderConstant T O B * r ^ 2 / w) :
    ∃ x : EuclideanSpace ℝ (ι × j),
      actualTerminalOutput ψ O (U.sol T) ((cellEvolution hT G B A hA x).sol T) = y ∧
      ∀ q, |x q / Real.sqrt (G.length q.1)| ≤ cap q := by
  let avg := terminalCellAverage U G ψ O B
  let len (q : ι × j) := G.length q.1
  let F x := actualTerminalOutput ψ O (U.sol T) ((cellEvolution hT G B A hA x).sol T)
  have hf : Continuous F := (continuous_actualTerminalOutput ψ O (U.sol T)).comp
    (cell_evolution_terminal_continuous hT G B hB hA hAskew)
  apply finite_cell_box_reachable len avg F cap (cellRemainderConstant T O B) w r
    (fun q ↦ G.length_pos q.1) (by unfold cellRemainderConstant; positivity) hw hr hG _ hf _ y hy
  · intro x
    rw [← first_order_integrated_eq_cellMatrix hT U G ψ O B x]
    exact physical_endpoint_quadratic hT G B hB hA hAskew U ψ hψ O x
  · exact fun q ↦ (mul_le_mul_of_nonneg_left (hρ q) hr).trans (hrow q)

omit [DecidableEq m] in
/-- **Certified cell averages.** With `‖k̄_c‖ ≤ M_c`, Theorem 1 holds for every `r ≥ 0` with
`r M_c / w ≤ b_c` for all cells. -/
theorem physical_cell_box_reachable_of_average_bounds
    {T : ℝ} (hT : 0 ≤ T) (G : ControlGrid ι T)
    (B : j → Matrix n n ℂ) (hB : ∀ k, (B k)ᴴ = B k)
    {A : ℝ → Matrix n n ℂ} (hA : IntervalIntegrable A volume 0 T)
    (hAskew : ∀ᵐ t, t ∈ Icc 0 T → (A t)ᴴ = -A t) (U : FundamentalSolution A 0 T)
    (ψ : EuclideanSpace ℂ n) (hψ : ‖ψ‖ = 1) (O : m → Matrix n n ℂ)
    (cap : ι × j → ℝ) {w r : ℝ} (hw : 0 < w) (hr : 0 ≤ r)
    (hG : ∀ x : m → ℝ, w * ‖(toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 ≤
      x ⬝ᵥ (gramian (cellMatrix (fun p ↦ G.length p.1) (terminalCellAverage U G ψ O B)) *ᵥ x))
    (M : ι × j → ℝ)
    (hM : ∀ q, ‖(toLp 2 fun l => terminalCellAverage U G ψ O B l q : EuclideanSpace ℝ m)‖ ≤ M q)
    (hrow : ∀ q, r * (M q / w) ≤ cap q)
    (y : EuclideanSpace ℝ m) (hy : ‖y‖ ≤ r - cellRemainderConstant T O B * r ^ 2 / w) :
    ∃ x : EuclideanSpace ℝ (ι × j),
      actualTerminalOutput ψ O (U.sol T) ((cellEvolution hT G B A hA x).sol T) = y ∧
      ∀ q, |x q / Real.sqrt (G.length q.1)| ≤ cap q := by
  classical
  exact physical_cell_box_reachable_of_row_bounds hT G B hB hA hAskew U ψ hψ O cap hw hr hG
    (fun q => M q / w) (cellAmplitudeRowNorm_le _ _ hw hG M hM) hrow y hy

end

end QuantumOutputControl
