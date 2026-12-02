import QuantumOutputControl.CellControls
import QuantumOutputControl.Variance
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Spectrum

namespace QuantumOutputControl

open MeasureTheory Set Filter Matrix intervalIntegral WithLp
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

variable {ι j m : Type*} [Fintype ι] [Fintype j] [Fintype m] [DecidableEq m]

/-- Outer product of a real readout kernel. -/
def kernelOuter (x : EuclideanSpace ℝ m) : Matrix m m ℝ := vecMulVec x.ofLp x.ofLp

omit [Fintype m] [DecidableEq m] in
theorem continuous_kernelOuter : Continuous (kernelOuter (m := m)) := by
  apply continuous_matrix
  intro i l
  exact (PiLp.continuous_apply 2 (fun _ : m ↦ ℝ) i).mul
    (PiLp.continuous_apply 2 (fun _ : m ↦ ℝ) l)

private def quadraticCLM (x : EuclideanSpace ℝ m) : Matrix m m ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A ↦ x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)
    map_add' := fun A B ↦ by rw [Matrix.add_mulVec, dotProduct_add]
    map_smul' := fun r A ↦ by
      rw [Matrix.smul_mulVec, dotProduct_smul]
      rfl }

omit [DecidableEq m] in
@[simp] private theorem quadraticCLM_apply (x : EuclideanSpace ℝ m) (A : Matrix m m ℝ) :
    quadraticCLM x A = x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := rfl

private def kernelProjection (x : EuclideanSpace ℝ m) : EuclideanSpace ℝ m →L[ℝ] ℝ :=
  innerSL ℝ x

omit [DecidableEq m] in
private theorem kernelProjection_apply (x y : EuclideanSpace ℝ m) :
    kernelProjection x y = x.ofLp ⬝ᵥ y.ofLp := by
  unfold kernelProjection
  simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm]

omit [DecidableEq m] in
private theorem quadratic_outer (x y : EuclideanSpace ℝ m) :
    quadraticCLM x (kernelOuter y) = (kernelProjection x y) ^ 2 := by
  rw [quadraticCLM_apply, kernelOuter, Matrix.vecMulVec_mulVec, dotProduct_smul,
    kernelProjection_apply, dotProduct_comm y.ofLp x.ofLp]
  change (x.ofLp ⬝ᵥ y.ofLp) * (x.ofLp ⬝ᵥ y.ofLp) = _
  rw [sq]

/-- Continuous readout Gramian on the selected channels. -/
def continuousKernelGramian (T : ℝ) (K : j → ℝ → EuclideanSpace ℝ m) : Matrix m m ℝ :=
  ∑ k, ∫ t in 0..T, kernelOuter (K k t)

/-- The literal vector mean on one cell. -/
def vectorCellAverage {T : ℝ} (G : ControlGrid ι T) (K : j → ℝ → EuclideanSpace ℝ m)
    (p : ι × j) : EuclideanSpace ℝ m :=
  (G.length p.1)⁻¹ • ∫ t in G.left p.1..G.right p.1, K p.2 t

/-- Gramian in exact orthonormal coordinates of the prescribed grid. -/
def cellKernelGramian {T : ℝ} (G : ControlGrid ι T) (K : j → ℝ → EuclideanSpace ℝ m) :
    Matrix m m ℝ :=
  ∑ p : ι × j, G.length p.1 • kernelOuter (vectorCellAverage G K p)

private theorem interval_sum_cells {T : ℝ} (G : ControlGrid ι T) (hT : 0 ≤ T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) (hf : Continuous f) :
    (∫ t in 0..T, f t) = ∑ i, ∫ t in G.left i..G.right i, f t := by
  rw [intervalIntegral.integral_of_le hT, ← G.covers]
  have h := integral_iUnion_fintype (s := fun i ↦ G.cell i) (μ := volume)
    (fun _ ↦ measurableSet_Ioc) G.partition
    (fun i ↦ ((hf.intervalIntegrable (G.left i) (G.right i)).1))
  change (∫ t in ⋃ i, G.cell i, f t) = _
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_of_le (G.positive i).le]
  rfl

omit [Fintype ι] [Fintype j] [DecidableEq m] in
private theorem cellProjectionAverage {T : ℝ} (G : ControlGrid ι T)
    (K : j → ℝ → EuclideanSpace ℝ m) (hK : ∀ k, Continuous (K k))
    (x : EuclideanSpace ℝ m) (p : ι × j) :
    kernelProjection x (vectorCellAverage G K p) =
      cellAverage (fun t ↦ kernelProjection x (K p.2 t)) (G.left p.1) (G.right p.1) := by
  rw [vectorCellAverage, map_smul, ← (kernelProjection x).intervalIntegral_comp_comm
    ((hK p.2).intervalIntegrable _ _), cellAverage, smul_eq_mul, div_eq_inv_mul]
  rfl

private theorem quadratic_variance_formula {T : ℝ} (G : ControlGrid ι T) (hT : 0 ≤ T)
    (K : j → ℝ → EuclideanSpace ℝ m) (hK : ∀ k, Continuous (K k))
    (x : EuclideanSpace ℝ m) :
    quadraticCLM x (continuousKernelGramian T K - cellKernelGramian G K) =
      ∑ p : ι × j, ∫ t in G.left p.1..G.right p.1,
        (kernelProjection x (K p.2 t) - kernelProjection x (vectorCellAverage G K p)) ^ 2 := by
  let L := quadraticCLM x
  change L (continuousKernelGramian T K - cellKernelGramian G K) = _
  rw [map_sub, continuousKernelGramian, cellKernelGramian, map_sum, map_sum]
  have hc (k : j) : L (∫ t in 0..T, kernelOuter (K k t)) =
      ∑ i, ∫ t in G.left i..G.right i, (kernelProjection x (K k t)) ^ 2 := by
    have hI : IntervalIntegrable (fun t ↦ kernelOuter (K k t)) volume 0 T :=
      (continuous_kernelOuter.comp (hK k)).intervalIntegrable _ _
    rw [← L.intervalIntegral_comp_comm hI]
    change (∫ t in 0..T, quadraticCLM x (kernelOuter (K k t))) = _
    simp_rw [quadratic_outer]
    exact interval_sum_cells G hT _ (((kernelProjection x).continuous.comp (hK k)).pow 2)
  simp_rw [hc, map_smul]
  simp only [L, quadratic_outer, smul_eq_mul]
  rw [Finset.sum_comm]
  have hProd := Fintype.sum_prod_type (fun p : ι × j ↦
    ∫ t in G.left p.1..G.right p.1, (kernelProjection x (K p.2 t)) ^ 2)
  rw [← hProd, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [cellProjectionAverage G K hK]
  exact cell_variance_identity _ _ _ (G.positive p.1)
    ((kernelProjection x).continuous.comp (hK p.2))

omit [Fintype m] [DecidableEq m] in
private theorem kernelOuter_transpose (x : EuclideanSpace ℝ m) :
    (kernelOuter x)ᵀ = kernelOuter x := by
  ext i l
  exact mul_comm _ _

private theorem kernel_variance_symmetric {T : ℝ} (G : ControlGrid ι T)
    (K : j → ℝ → EuclideanSpace ℝ m) (hK : ∀ k, Continuous (K k)) :
    (continuousKernelGramian T K - cellKernelGramian G K).IsHermitian := by
  let L := (Matrix.transposeLinearEquiv m m ℝ ℝ).toLinearMap.toContinuousLinearMap
  change L (continuousKernelGramian T K - cellKernelGramian G K) = _
  rw [map_sub, continuousKernelGramian, cellKernelGramian, map_sum, map_sum]
  have hI (k : j) : L (∫ t in 0..T, kernelOuter (K k t)) = ∫ t in 0..T, kernelOuter (K k t) := by
    have hJ : IntervalIntegrable (fun t ↦ kernelOuter (K k t)) volume 0 T :=
      (continuous_kernelOuter.comp (hK k)).intervalIntegrable _ _
    rw [← L.intervalIntegral_comp_comm hJ]
    exact intervalIntegral.integral_congr fun t _ ↦ kernelOuter_transpose (K k t)
  simp_rw [hI, map_smul]
  congr 2
  funext p
  exact congrArg (G.length p.1 • ·) (kernelOuter_transpose (vectorCellAverage G K p))

/-- The exact difference of Gramians is the sum of the centered cell covariance matrices. -/
theorem cell_gramian_variance_identity {T : ℝ} (G : ControlGrid ι T) (hT : 0 ≤ T)
    (K : j → ℝ → EuclideanSpace ℝ m) (hK : ∀ k, Continuous (K k)) :
    continuousKernelGramian T K - cellKernelGramian G K =
      ∑ p : ι × j, ∫ t in G.left p.1..G.right p.1,
        kernelOuter (K p.2 t - vectorCellAverage G K p) := by
  let A := continuousKernelGramian T K - cellKernelGramian G K
  let g (p : ι × j) (t : ℝ) := kernelOuter (K p.2 t - vectorCellAverage G K p)
  let B := ∑ p : ι × j, ∫ t in G.left p.1..G.right p.1, g p t
  have hg (p : ι × j) : IntervalIntegrable (g p) volume (G.left p.1) (G.right p.1) :=
    (continuous_kernelOuter.comp ((hK p.2).sub continuous_const)).intervalIntegrable _ _
  have hB : B.IsHermitian := by
    let L := (Matrix.transposeLinearEquiv m m ℝ ℝ).toLinearMap.toContinuousLinearMap
    change L B = B
    unfold B
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [← L.intervalIntegral_comp_comm (hg p)]
    exact intervalIntegral.integral_congr fun t _ ↦ kernelOuter_transpose _
  have hQ (x : EuclideanSpace ℝ m) : quadraticCLM x A = quadraticCLM x B := by
    change quadraticCLM x A =
      quadraticCLM x (∑ p : ι × j, ∫ t in G.left p.1..G.right p.1, g p t)
    rw [quadratic_variance_formula G hT K hK, map_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [← (quadraticCLM x).intervalIntegral_comp_comm (hg p)]
    apply intervalIntegral.integral_congr
    intro t _
    change _ = quadraticCLM x (kernelOuter (K p.2 t - vectorCellAverage G K p))
    rw [quadratic_outer, map_sub]
  have hS := kernel_variance_symmetric G K hK
  have hM : (A - B).IsHermitian := hS.sub hB
  have hInner (x : EuclideanSpace ℝ m) :
      inner ℝ (Matrix.toEuclideanLin (A - B) x) x = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change quadraticCLM x (A - B) = 0
    rw [map_sub, hQ x, sub_self]
  have h0 := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).inner_map_self_eq_zero.mp hInner
  apply sub_eq_zero.mp
  apply (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := m)).injective
  rw [h0, map_zero]

omit [Fintype ι] [Fintype j] [DecidableEq m] in
private theorem projected_kernel_lipschitz {T : ℝ} (G : ControlGrid ι T)
    (K : j → ℝ → EuclideanSpace ℝ m) (L : j → ℝ)
    (hL : ∀ k, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖K k s - K k t‖ ≤ L k * |s - t|)
    (x : EuclideanSpace ℝ m) (p : ι × j)
    (s : ℝ) (hs : s ∈ Icc (G.left p.1) (G.right p.1))
    (t : ℝ) (ht : t ∈ Icc (G.left p.1) (G.right p.1)) :
    |kernelProjection x (K p.2 s) - kernelProjection x (K p.2 t)| ≤
      (‖x‖ * L p.2) * |s - t| := by
  have hi := Icc_subset_Icc (G.inside p.1).1 (G.inside p.1).2
  rw [← map_sub, ← Real.norm_eq_abs]
  exact (norm_inner_le_norm x (K p.2 s - K p.2 t)).trans
    (by simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (hL p.2 s (hi hs) t (hi ht)) (norm_nonneg x))

/-- The exact matrix variance is positive and the operator-norm mesh constant is 1/12. -/
theorem cell_gramian_variance_norm_bound {T : ℝ} (G : ControlGrid ι T) (hT : 0 ≤ T)
    (K : j → ℝ → EuclideanSpace ℝ m) (hK : ∀ k, Continuous (K k))
    (L : j → ℝ)
    (hL : ∀ k, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖K k s - K k t‖ ≤ L k * |s - t|) :
    ‖continuousKernelGramian T K - cellKernelGramian G K‖ ≤
      ∑ p : ι × j, L p.2 ^ 2 * G.length p.1 ^ 3 / 12 := by
  let M := continuousKernelGramian T K - cellKernelGramian G K
  let C := ∑ p : ι × j, L p.2 ^ 2 * G.length p.1 ^ 3 / 12
  have hC : 0 ≤ C := Finset.sum_nonneg fun p _ ↦ by have := G.length_pos p.1; positivity
  have hV (x : EuclideanSpace ℝ m) : 0 ≤ quadraticCLM x M := by
    rw [quadratic_variance_formula G hT K hK]
    exact Finset.sum_nonneg fun p _ ↦ intervalIntegral.integral_nonneg_of_forall
      (G.positive p.1).le fun _ ↦ sq_nonneg _
  have hB (x : EuclideanSpace ℝ m) : quadraticCLM x M ≤ C * ‖x‖ ^ 2 := by
    rw [quadratic_variance_formula G hT K hK]
    calc
      _ ≤ ∑ p : ι × j, (‖x‖ * L p.2) ^ 2 * G.length p.1 ^ 3 / 12 := by
        apply Finset.sum_le_sum
        intro p _
        have hfc : Continuous (fun t ↦ kernelProjection x (K p.2 t)) :=
          (kernelProjection x).continuous.comp (hK p.2)
        rw [cellProjectionAverage G K hK, ← cell_variance_identity _ _ _
          (G.positive p.1) hfc]
        exact cell_variance_mesh_bound _ _ _ _ (G.positive p.1)
          hfc (projected_kernel_lipschitz G K L hL x p)
      _ = _ := by
        unfold C
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let Mclm := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hM : Mclm.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (kernel_variance_symmetric G K hK)
  change ‖Mclm‖ ≤ C
  rw [Mclm.norm_eq_iSup_rayleighQuotient hM]
  apply ciSup_le
  intro x
  have hn : Mclm.reApplyInnerSelf x = quadraticCLM x M := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, quadraticCLM_apply,
      EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  by_cases hx : x = 0
  · simpa [hx, ContinuousLinearMap.rayleighQuotient] using hC
  rw [ContinuousLinearMap.rayleighQuotient, hn, abs_div, abs_of_nonneg (hV x), abs_sq]
  exact (div_le_iff₀ (by positivity : 0 < ‖x‖ ^ 2)).mpr (hB x)

/-- The global mesh-width form of the sharp cell estimate. -/
theorem cell_gramian_mesh_width_bound {T δ : ℝ} (G : ControlGrid ι T) (hT : 0 ≤ T)
    (K : j → ℝ → EuclideanSpace ℝ m) (hK : ∀ k, Continuous (K k))
    (L : j → ℝ)
    (hL : ∀ k, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖K k s - K k t‖ ≤ L k * |s - t|)
    (hδ : ∀ i, G.length i ≤ δ) :
    ‖continuousKernelGramian T K - cellKernelGramian G K‖ ≤
      T * δ ^ 2 * (∑ k, L k ^ 2) / 12 := by
  refine (cell_gramian_variance_norm_bound G hT K hK L hL).trans ?_
  calc
    _ ≤ ∑ p : ι × j, L p.2 ^ 2 * (G.length p.1 * δ ^ 2) / 12 := by
      apply Finset.sum_le_sum
      intro p _
      have hg := G.length_pos p.1
      have hpow := pow_le_pow_left₀ hg.le (hδ p.1) 2
      have h := mul_le_mul_of_nonneg_left hpow hg.le
      have h' : G.length p.1 ^ 3 ≤ G.length p.1 * δ ^ 2 := by nlinarith only [h]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h' (sq_nonneg _)) (by norm_num)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ i, G.length i * ((δ ^ 2 / 12) * ∑ k, L k ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by rw [← Finset.sum_mul, G.total_length hT]; ring

end

end QuantumOutputControl
