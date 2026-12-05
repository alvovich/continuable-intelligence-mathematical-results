import APQuadratic.Scalar
import APQuadratic.Basic

/-!
# The two sets and one step of alternating projections

`setA c N` is `{x ∈ ℝ^(N+1) : x_i^(c+2) ≤ x_{i+1}}` and `setB N` is `{x : x_N ≤ 0}`; `c` is even.
The nearest point of `setA c N` to `base c N σ = (σ, σ^d, …, σ^(d^(N-1)), 0)`, `d = c + 2`, is
`curve c N s = (s, s^d, …, s^(d^N))` when `s` is the next parameter; the nearest point of `setB N`
to `curve c N s` is `base c N s`.
-/

set_option autoImplicit false

namespace APQuadratic

open Finset
open scoped InnerProductSpace

/-- The set `x_i^(c+2) ≤ x_{i+1}`. -/
def setA (c N : ℕ) : Set (E (N + 1)) := {x | ∀ i : Fin N, x i.castSucc ^ (c + 2) ≤ x i.succ}

/-- The half-space `x_N ≤ 0`. -/
def setB (N : ℕ) : Set (E (N + 1)) := {x | x (Fin.last N) ≤ 0}

/-- The point of the curve. -/
noncomputable def curve (c N : ℕ) (s : ℝ) : E (N + 1) :=
  WithLp.toLp 2 fun i => s ^ (c + 2) ^ (i : ℕ)

/-- Its projection to the half-space. -/
noncomputable def base (c N : ℕ) (s : ℝ) : E (N + 1) :=
  WithLp.toLp 2 fun i => if (i : ℕ) = N then 0 else s ^ (c + 2) ^ (i : ℕ)

theorem curve_apply (c N : ℕ) (s : ℝ) (i : Fin (N + 1)) :
    curve c N s i = s ^ (c + 2) ^ (i : ℕ) := rfl

theorem base_apply (c N : ℕ) (s : ℝ) (i : Fin (N + 1)) :
    base c N s i = if (i : ℕ) = N then 0 else s ^ (c + 2) ^ (i : ℕ) := rfl

theorem curve_mem (c N : ℕ) (s : ℝ) : curve c N s ∈ setA c N := by
  intro i
  rw [curve_apply, curve_apply, Fin.val_castSucc, Fin.val_succ, ← pow_mul, pow_succ]

theorem base_mem (c N : ℕ) (s : ℝ) : base c N s ∈ setB N := by
  change base c N s (Fin.last N) ≤ 0
  rw [base_apply, Fin.val_last, if_pos rfl]

theorem inner_eq_sum {n : ℕ} (u v : E n) : ⟪u, v⟫_ℝ = ∑ i, u i * v i := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- A variational inequality gives a nearest point. -/
theorem isNearest_of_inner {n : ℕ} {S : Set (E n)} {x y : E n} (hy : y ∈ S)
    (h : ∀ z ∈ S, ⟪x - y, z - y⟫_ℝ ≤ 0) : IsNearest S x y := by
  refine ⟨hy, fun z hz => ?_⟩
  have e : x - z = (x - y) - (z - y) := by abel
  have h1 : ‖x - y‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
    rw [e, norm_sub_sq_real (x - y) (z - y)]
    have := h z hz
    nlinarith [sq_nonneg ‖z - y‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

theorem isNearest_base (c N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    IsNearest (setB N) (curve c N s) (base c N s) := by
  refine isNearest_of_inner (base_mem c N s) fun z hz => ?_
  have hz' : z (Fin.last N) ≤ 0 := hz
  rw [inner_eq_sum, Fin.sum_univ_castSucc, sum_eq_zero, zero_add]
  · simp only [PiLp.sub_apply, curve_apply, base_apply, Fin.val_last, if_true, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hz'
  · intro i _
    simp only [PiLp.sub_apply, curve_apply, base_apply, Fin.val_castSucc]
    rw [if_neg i.2.ne, sub_self, zero_mul]

/-- Summation by parts against the multipliers. -/
theorem sum_multipliers (N : ℕ) (hN : 1 ≤ N) (L g w B : ℕ → ℝ) (h0 : B 0 = L 0 * g 0)
    (hmid : ∀ j, j + 1 ≤ N - 1 → B (j + 1) = L (j + 1) * g (j + 1) - L j)
    (hlast : B N = -L (N - 1)) :
    ∑ j ∈ range (N + 1), B j * w j = ∑ j ∈ range N, L j * (g j * w j - w (j + 1)) := by
  have key : ∀ M, M ≤ N - 1 → ∑ j ∈ range (M + 1), B j * w j =
      ∑ j ∈ range M, L j * (g j * w j - w (j + 1)) + L M * g M * w M := by
    intro M
    induction M with
    | zero => intro _; simp [h0]
    | succ M ih =>
      intro hM
      rw [sum_range_succ, ih (by omega), sum_range_succ, hmid M hM]
      ring
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [sum_range_succ, key M (by omega), sum_range_succ, hlast]
  have e : M + 1 - 1 = M := by omega
  rw [e]
  ring

/-- The tangent of an even power. -/
theorem pow_tangent {c : ℕ} (hc : Even c) {a z : ℝ} (ha : 0 < a) :
    (c + 2) * a ^ (c + 1) * (z - a) ≤ z ^ (c + 2) - a ^ (c + 2) := by
  set u := z / a - 1 with hu
  have hz : z = a * (1 + u) := by rw [hu]; field_simp; ring
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hbern : 1 + ((c + 2 : ℕ) : ℝ) * u ≤ (1 + u) ^ (c + 2) := by
    rcases le_or_gt (-2) u with h | h
    · exact one_add_mul_le_pow h (c + 2)
    · have h1 : 0 ≤ (1 + u) ^ (c + 2) := (hc.add even_two).pow_nonneg _
      push_cast
      nlinarith
  have hpos : 0 < a ^ (c + 2) := by positivity
  push_cast at hbern
  have h1 := mul_le_mul_of_nonneg_left hbern hpos.le
  have e1 : z ^ (c + 2) = a ^ (c + 2) * (1 + u) ^ (c + 2) := by rw [hz, mul_pow]
  have e2 : (c + 2) * a ^ (c + 1) * (z - a) = a ^ (c + 2) * ((c + 2) * u) := by
    have : z - a = a * u := by rw [hz]; ring
    rw [this]; ring
  rw [e1, e2]
  linarith

/-- The nearest point of `setA c N` to `base c N σ`. -/
theorem isNearest_curve (c N : ℕ) (hc : Even c) (hN : 1 ≤ N) {σ s x : ℝ} (hs : 0 < s) (hsσ : s ≤ σ)
    (hx : 0 ≤ x) (hσ : σ = s * (1 + (c + 2) * x)) (hmu : mu c N σ s (N - 1) * s ^ c = x) :
    IsNearest (setA c N) (base c N σ) (curve c N s) := by
  refine isNearest_of_inner (curve_mem c N s) fun z hz => ?_
  set L : ℕ → ℝ := fun j => mu c N σ s (N - 1 - j) with hL
  set a : ℕ → ℝ := fun j => s ^ (c + 2) ^ j with ha
  set z' : ℕ → ℝ := fun j => if hj : j < N + 1 then z ⟨j, hj⟩ else 0 with hz'
  set w : ℕ → ℝ := fun j => z' j - a j with hw
  set g : ℕ → ℝ := fun j => (c + 2) * a j ^ (c + 1) with hg
  set B : ℕ → ℝ := fun j => (if j = N then 0 else σ ^ (c + 2) ^ j) - a j with hB
  have hmu0 : 0 ≤ mu c N σ s (N - 1) := by
    have h1 : 0 ≤ mu c N σ s (N - 1) * s ^ c := by rw [hmu]; exact hx
    exact nonneg_of_mul_nonneg_left h1 (by positivity)
  have hLnonneg : ∀ j, 0 ≤ L j := fun j => mu_nonneg_of hs hsσ hmu0 _ (by omega)
  have hinner : ⟪base c N σ - curve c N s, z - curve c N s⟫_ℝ =
      ∑ j ∈ range (N + 1), B j * w j := by
    rw [inner_eq_sum, ← Fin.sum_univ_eq_sum_range (fun j => B j * w j)]
    refine sum_congr rfl fun i _ => ?_
    simp only [PiLp.sub_apply, curve_apply, base_apply, hB, hw, ha, hz']
    rw [dif_pos i.2]
  have h0 : B 0 = L 0 * g 0 := by
    simp only [hB, hL, hg, ha, Nat.sub_zero, pow_zero, pow_one]
    rw [if_neg (by omega)]
    have e : mu c N σ s (N - 1) * ((c + 2) * s ^ (c + 1)) = s * ((c + 2) * x) := by
      rw [← hmu]; ring
    rw [e]
    linarith
  have hmid : ∀ j, j + 1 ≤ N - 1 → B (j + 1) = L (j + 1) * g (j + 1) - L j := by
    intro j hj
    simp only [hB, hL, hg, ha]
    rw [if_neg (by omega)]
    have e1 : N - 1 - j = (N - 1 - (j + 1)) + 1 := by omega
    have e2 : N - 1 - (N - 1 - (j + 1)) = j + 1 := by omega
    rw [e1, mu, e2, ← pow_mul, mul_add ((c + 2) ^ (j + 1)) c 1, mul_one, pow_add]
    ring
  have hlast : B N = -L (N - 1) := by
    simp only [hB, hL, ha, if_true, Nat.sub_self, mu]
    ring
  rw [hinner, sum_multipliers N hN L g w B h0 hmid hlast]
  refine sum_nonpos fun j hj => ?_
  have hjN := mem_range.1 hj
  refine mul_nonpos_of_nonneg_of_nonpos (hLnonneg j) ?_
  have hzj : z' j ^ (c + 2) ≤ z' (j + 1) := by
    have h := hz ⟨j, hjN⟩
    simp only [hz']
    rw [dif_pos (by omega), dif_pos (by omega)]
    exact h
  have haj : a (j + 1) = a j ^ (c + 2) := by
    simp only [ha]
    rw [← pow_mul, pow_succ]
  have haj0 : 0 < a j := by simp only [ha]; positivity
  have htan := pow_tangent hc (z := z' j) haj0
  simp only [hw, hg]
  rw [haj]
  linarith

/-- The two sets meet in one point. -/
theorem inter_eq (c N : ℕ) (hc : Even c) (hN : 1 ≤ N) : setA c N ∩ setB N = {0} := by
  have heven : Even (c + 2) := hc.add even_two
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hA, hB⟩
    have hB' : x (Fin.last N) ≤ 0 := hB
    have hstep : ∀ j (hj : j + 1 < N + 1), x ⟨j, by omega⟩ ^ (c + 2) ≤ x ⟨j + 1, hj⟩ := by
      intro j hj
      exact hA ⟨j, by omega⟩
    have key : ∀ k (hk : k ≤ N), x ⟨N - k, by omega⟩ = 0 := by
      intro k
      induction k with
      | zero =>
        intro _
        obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        have h1 := hstep M (by omega)
        have h2 : x ⟨M + 1, by omega⟩ ≤ 0 := hB'
        have h3 : 0 ≤ x ⟨M + 1, by omega⟩ := (heven.pow_nonneg _).trans h1
        exact le_antisymm h2 h3
      | succ k ih =>
        intro hk
        have h1 := hstep (N - (k + 1)) (by omega)
        have e : (⟨N - (k + 1) + 1, by omega⟩ : Fin (N + 1)) = ⟨N - k, by omega⟩ := by
          ext; simp only; omega
        rw [e, ih (by omega)] at h1
        exact pow_eq_zero_iff (by omega) |>.1 (le_antisymm h1 (heven.pow_nonneg _))
    ext i
    have h := key (N - i) (by omega)
    have e : (⟨N - (N - (i : ℕ)), by omega⟩ : Fin (N + 1)) = i := by
      ext; simp only; have := i.2; omega
    rw [e] at h
    simpa using h
  · rintro rfl
    refine ⟨fun i => by simp, ?_⟩
    change (0 : E (N + 1)) (Fin.last N) ≤ 0
    simp

/-! ### The classes of the sets -/

theorem isConvexPolynomialSet_setA (c N : ℕ) (hc : Even c) :
    IsConvexPolynomialSet (c + 2) (setA c N) := by
  have heven : Even (c + 2) := hc.add even_two
  refine ⟨N, fun j => MvPolynomial.X j.castSucc ^ (c + 2) - MvPolynomial.X j.succ, fun j => ?_,
    fun j => ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X_pow]
    · rw [MvPolynomial.totalDegree_X]; omega
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have h := (Even.convexOn_pow (𝕜 := ℝ) heven).2 (Set.mem_univ (x j.castSucc))
      (Set.mem_univ (y j.castSucc)) ha hb hab
    simp only [map_sub, map_pow, MvPolynomial.eval_X, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at h ⊢
    linarith
  · ext x
    simp only [setA, Set.mem_ofPred_eq, map_sub, map_pow, MvPolynomial.eval_X, sub_nonpos]

theorem isConvexPolynomialSet_setB (d N : ℕ) (hd : 1 ≤ d) : IsConvexPolynomialSet d (setB N) := by
  refine ⟨1, fun _ => MvPolynomial.X (Fin.last N), fun _ => ?_, fun _ => ?_, ?_⟩
  · rw [MvPolynomial.totalDegree_X]; exact hd
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [MvPolynomial.eval_X, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, le_refl]
  · ext x
    simp only [setB, Set.mem_ofPred_eq, MvPolynomial.eval_X, forall_const]

theorem isConvexQuadraticSet_setA (N : ℕ) : IsConvexQuadraticSet (setA 0 N) := by
  classical
  refine ⟨N, fun j => Matrix.diagonal fun i => if i = j.castSucc then 1 else 0,
    fun j i => if i = j.succ then -1 else 0, fun _ => 0, fun j => ?_, ?_⟩
  · refine Matrix.PosSemidef.diagonal fun i => ?_
    change (0 : ℝ) ≤ if i = j.castSucc then 1 else 0
    split_ifs <;> norm_num
  · ext x
    simp only [setA, Set.mem_ofPred_eq, zero_add]
    refine forall_congr' fun j => ?_
    have h1 : ∑ i, ∑ i', x i *
        (Matrix.diagonal fun i => if i = j.castSucc then (1 : ℝ) else 0) i i' * x i' =
        x j.castSucc ^ 2 := by
      rw [sum_eq_single j.castSucc]
      · rw [sum_eq_single j.castSucc]
        · rw [Matrix.diagonal_apply_eq, if_pos rfl]; ring
        · intro i' _ hi'
          rw [Matrix.diagonal_apply_ne _ (Ne.symm hi')]; ring
        · intro h; exact absurd (mem_univ _) h
      · intro i _ hi
        refine sum_eq_zero fun i' _ => ?_
        rcases eq_or_ne i i' with rfl | hii
        · rw [Matrix.diagonal_apply_eq, if_neg hi]; ring
        · rw [Matrix.diagonal_apply_ne _ hii]; ring
      · intro h; exact absurd (mem_univ _) h
    have h2 : ∑ i, (if i = j.succ then (-1 : ℝ) else 0) * x i = -x j.succ := by
      rw [sum_eq_single j.succ]
      · rw [if_pos rfl]; ring
      · intro i _ hi
        rw [if_neg hi, zero_mul]
      · intro h; exact absurd (mem_univ _) h
    rw [h1, h2, add_zero]
    constructor <;> intro h <;> linarith

theorem isConvexQuadraticSet_setB (N : ℕ) : IsConvexQuadraticSet (setB N) := by
  classical
  refine ⟨1, fun _ => 0, fun _ i => if i = Fin.last N then 1 else 0, fun _ => 0,
    fun _ => Matrix.PosSemidef.zero, ?_⟩
  ext x
  simp only [setB, Set.mem_ofPred_eq]
  have h2 : ∑ i, (if i = Fin.last N then (1 : ℝ) else 0) * x i = x (Fin.last N) := by
    rw [sum_eq_single (Fin.last N)]
    · rw [if_pos rfl]; ring
    · intro i _ hi
      rw [if_neg hi, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  simp only [Matrix.zero_apply, mul_zero, zero_mul, sum_const_zero, zero_add, add_zero, h2,
    forall_const]

end APQuadratic
