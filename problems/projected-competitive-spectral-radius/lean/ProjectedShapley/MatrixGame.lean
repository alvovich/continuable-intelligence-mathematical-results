import ProjectedShapley.Projection
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Finset.Max

open scoped BigOperators Matrix

namespace ProjectedShapley

section MatrixGame

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Total mass of a row vector for the normalized positive orthant. -/
def mass (x : ι → ℝ) : ℝ := ∑ i, x i

/-- Normalized strictly positive rows. -/
def PositiveRow (ι : Type*) [Fintype ι] :=
  {x : ι → ℝ // (∀ i, 0 < x i) ∧ mass x = 1}

theorem vecMul_pos (x : PositiveRow ι) (M : Matrix ι ι ℝ)
    (hM : ∀ i j, 0 < M i j) (j : ι) : 0 < (x.val ᵥ* M) j := by
  change 0 < ∑ i, x.val i * M i j
  exact Finset.sum_pos (fun i _ => mul_pos (x.property.1 i) (hM i j)) Finset.univ_nonempty

theorem roundMass_pos (x : PositiveRow ι) (M : Matrix ι ι ℝ)
    (hM : ∀ i j, 0 < M i j) : 0 < mass (x.val ᵥ* M) :=
  Finset.sum_pos (fun j _ => vecMul_pos x M hM j) Finset.univ_nonempty

noncomputable def normalizedRow (x : PositiveRow ι) (M : Matrix ι ι ℝ)
    (hM : ∀ i j, 0 < M i j) : PositiveRow ι :=
  ⟨fun j => (x.val ᵥ* M) j / mass (x.val ᵥ* M),
    fun j => div_pos (vecMul_pos x M hM j) (roundMass_pos x M hM),
    by
      unfold mass
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ (roundMass_pos x M hM).ne'⟩

theorem positive_mul (A B : Matrix ι ι ℝ) (hA : ∀ i j, 0 < A i j)
    (hB : ∀ i j, 0 < B i j) (i j : ι) : 0 < (A * B) i j := by
  change 0 < ∑ k, A i k * B k j
  exact Finset.sum_pos (fun k _ => mul_pos (hA i k) (hB k j)) Finset.univ_nonempty

/-- Coordinate-ratio upper bound appearing in the directed Funk distance. -/
noncomputable def ratioMax (x y : PositiveRow ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => x.val i / y.val i

theorem one_le_ratioMax (x y : PositiveRow ι) : 1 ≤ ratioMax x y := by
  by_contra! h
  have hcoord (i : ι) : x.val i < y.val i := by
    have hi : x.val i / y.val i ≤ ratioMax x y :=
      Finset.le_sup' (fun j => x.val j / y.val j) (Finset.mem_univ i)
    have hlt := hi.trans_lt h
    simpa only [one_mul] using (div_lt_iff₀ (y.property.1 i)).mp hlt
  have hs : mass x.val < mass y.val :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hcoord i
  rw [x.property.2, y.property.2] at hs
  exact (lt_irrefl _ hs)

noncomputable def funk (x y : PositiveRow ι) : ℝ := Real.log (ratioMax x y)

noncomputable def hilbert (x y : PositiveRow ι) : ℝ := funk x y + funk y x

theorem funk_nonneg (x y : PositiveRow ι) : 0 ≤ funk x y :=
  Real.log_nonneg (one_le_ratioMax x y)

theorem funk_le_hilbert (x y : PositiveRow ι) : funk x y ≤ hilbert x y :=
  le_add_of_nonneg_right (funk_nonneg y x)

theorem hilbert_comm (x y : PositiveRow ι) : hilbert x y = hilbert y x := add_comm _ _

theorem hilbert_abs_bound (v : PositiveRow ι → ℝ)
    (h : ∀ x y, v x - v y ≤ funk x y) (x y : PositiveRow ι) :
    |v x - v y| ≤ hilbert x y := by
  refine abs_le.mpr ⟨?_, (h x y).trans (funk_le_hilbert x y)⟩
  have hr := (h y x).trans (funk_le_hilbert y x)
  rw [hilbert_comm] at hr
  linarith

/-- Unnormalized mass factors multiply along chronological row products. -/
theorem mass_vecMul_mul (x : PositiveRow ι) (A B : Matrix ι ι ℝ)
    (hA : ∀ i j, 0 < A i j) :
    mass (x.val ᵥ* (A * B)) = mass (x.val ᵥ* A) * mass ((normalizedRow x A hA).val ᵥ* B) := by
  let r := mass (x.val ᵥ* A)
  have hr : r ≠ 0 := (roundMass_pos x A hA).ne'
  have hrow : x.val ᵥ* A = r • (normalizedRow x A hA).val := by
    funext i
    change (x.val ᵥ* A) i = r * ((x.val ᵥ* A) i / r)
    field_simp
  calc
    mass (x.val ᵥ* (A * B)) = mass ((r • (normalizedRow x A hA).val) ᵥ* B) := by
      rw [← Matrix.vecMul_vecMul, hrow]
    _ = r * mass ((normalizedRow x A hA).val ᵥ* B) := by
      rw [Matrix.smul_vecMul]
      simp only [mass, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

end MatrixGame

section InvariantRegion

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {A B Y : Type*}
variable (as : Finset A) (bs : Finset B) (ha : as.Nonempty) (hb : bs.Nonempty)
variable (matA : A → Matrix ι ι ℝ) (matB : B → Matrix ι ι ℝ)
variable (hpA : ∀ a i j, 0 < matA a i j) (hpB : ∀ b i j, 0 < matB b i j)
variable (region : Set (PositiveRow ι))
variable (hreg : ∀ x : region, ∀ a b,
  normalizedRow x.val (matA a * matB b) (positive_mul _ _ (hpA a) (hpB b)) ∈ region)

noncomputable def matrixReward (x : region) (a : A) (b : B) : ℝ :=
  Real.log (mass (x.val.val ᵥ* (matA a * matB b)))

noncomputable def matrixNext (x : region) (a : A) (b : B) : region :=
  ⟨normalizedRow x.val (matA a * matB b) (positive_mul _ _ (hpA a) (hpB b)), hreg x a b⟩

/-- Transfer the directed Funk estimates to the finite game on an invariant section. -/
theorem matrix_finite_horizon (embed : Y → region) (round : region → Y)
    (v : region → ℝ) (rho loss gain vmin vmax : ℝ)
    (heig : ∀ x, shapley as bs ha hb (matrixReward matA matB region)
      (matrixNext matA matB hpA hpB region hreg) v x = v x + rho)
    (hlip : ∀ x x', v x - v x' ≤ funk x.val x'.val)
    (hround : ∀ y a, a ∈ as → ∀ b, b ∈ bs →
      let x := matrixNext matA matB hpA hpB region hreg (embed y) a b
      funk x.val (embed (round x)).val ≤ loss ∧
      funk (embed (round x)).val x.val ≤ gain)
    (hmin : ∀ y, vmin ≤ v (embed y)) (hmax : ∀ y, v (embed y) ≤ vmax)
    (n : ℕ) (hn : 0 < n) (y : Y) :
    let G := projected as bs ha hb (matrixReward matA matB region)
      (matrixNext matA matB hpA hpB region hreg) embed round
    rho - loss - (vmax - vmin) / (n : ℝ) ≤ (G^[n]) 0 y / (n : ℝ) ∧
    (G^[n]) 0 y / (n : ℝ) ≤ rho + gain + (vmax - vmin) / (n : ℝ) := by
  apply directional_finite_horizon _ _ _ _ _ _ _ _ _ _ _ _ _ _ heig _ hmin hmax n hn y
  intro z a hza b hzb
  let x := matrixNext matA matB hpA hpB region hreg (embed z) a b
  have hl := (hlip x (embed (round x))).trans (hround z a hza b hzb).1
  have hu := (hlip (embed (round x)) x).trans (hround z a hza b hzb).2
  exact ⟨by linarith, by linarith⟩

theorem matrix_hilbert_bound [Fintype Y] [Nonempty Y] (embed : Y → region) (round : region → Y)
    (v : region → ℝ) (rho h : ℝ)
    (heig : ∀ x, shapley as bs ha hb (matrixReward matA matB region)
      (matrixNext matA matB hpA hpB region hreg) v x = v x + rho)
    (hlip : ∀ x x', v x - v x' ≤ funk x.val x'.val)
    (hround : ∀ y a, a ∈ as → ∀ b, b ∈ bs →
      let x := matrixNext matA matB hpA hpB region hreg (embed y) a b
      hilbert x.val (embed (round x)).val ≤ h)
    (n : ℕ) (hn : 0 < n) (y : Y) :
    let G := projected as bs ha hb (matrixReward matA matB region)
      (matrixNext matA matB hpA hpB region hreg) embed round
    |(G^[n]) 0 y / (n : ℝ) - rho| ≤ h + (gridMax (v ∘ embed) - gridMin (v ∘ embed)) / (n : ℝ) := by
  have hs := matrix_finite_horizon as bs ha hb matA matB hpA hpB region hreg
    embed round v rho h h (gridMin (v ∘ embed)) (gridMax (v ∘ embed)) heig hlip
    (fun z a hza b hzb => by
      let x := matrixNext matA matB hpA hpB region hreg (embed z) a b
      let x' := embed (round x)
      have hdist := hround z a hza b hzb
      exact ⟨(funk_le_hilbert x.val x'.val).trans hdist,
        (funk_le_hilbert x'.val x.val).trans ((hilbert_comm _ _).trans_le hdist)⟩)
    (gridMin_le _) (le_gridMax _) n hn y
  exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩

theorem matrix_posterior_interval [Nonempty Y] (embed : Y → region) (round : region → Y)
    (v : region → ℝ) (w : Y → ℝ) (rho loss gain a b vmin vmax wmin wmax : ℝ)
    (heig : ∀ x, shapley as bs ha hb (matrixReward matA matB region)
      (matrixNext matA matB hpA hpB region hreg) v x = v x + rho)
    (hlip : ∀ x x', v x - v x' ≤ funk x.val x'.val)
    (hround : ∀ y a, a ∈ as → ∀ b, b ∈ bs →
      let x := matrixNext matA matB hpA hpB region hreg (embed y) a b
      funk x.val (embed (round x)).val ≤ loss ∧
      funk (embed (round x)).val x.val ≤ gain)
    (hw : ∀ y,
      let G := projected as bs ha hb (matrixReward matA matB region)
        (matrixNext matA matB hpA hpB region hreg) embed round
      w y + a ≤ G w y ∧ G w y ≤ w y + b)
    (hvmin : ∀ y, vmin ≤ v (embed y)) (hvmax : ∀ y, v (embed y) ≤ vmax)
    (hwmin : ∀ y, wmin ≤ w y) (hwmax : ∀ y, w y ≤ wmax) :
    a - gain ≤ rho ∧ rho ≤ b + loss := by
  let reward := matrixReward matA matB region
  let next := matrixNext matA matB hpA hpB region hreg
  have hr (y : Y) (a' : A) (ha' : a' ∈ as) (b' : B) (hb' : b' ∈ bs) :
      let x := next (embed y) a' b'
      v x - loss ≤ v (embed (round x)) ∧ v (embed (round x)) ≤ v x + gain := by
    let x := next (embed y) a' b'
    have hl := (hlip x (embed (round x))).trans (hround y a' ha' b' hb').1
    have hu := (hlip (embed (round x)) x).trans (hround y a' ha' b' hb').2
    exact ⟨by linarith, by linarith⟩
  exact posterior_interval as bs ha hb reward next embed round (v ∘ embed) w
    rho loss gain a b vmin vmax wmin wmax
    (projection_residual as bs ha hb reward next embed round v rho loss gain heig hr)
    hw hvmin hvmax hwmin hwmax

end InvariantRegion

end ProjectedShapley
