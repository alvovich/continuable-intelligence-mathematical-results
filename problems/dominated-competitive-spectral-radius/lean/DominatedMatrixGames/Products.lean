import DominatedMatrixGames.Comparison
import DominatedMatrixGames.Strategies
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace DominatedMatrixGames

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

abbrev RealMatrix (d : Type*) := Matrix d d ℝ

/-- The Euclidean action of a real matrix. -/
def act (M : RealMatrix d) (v : EuclideanSpace ℝ d) : EuclideanSpace ℝ d :=
  (Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ) M) v

theorem act_mul (M N : RealMatrix d) (v : EuclideanSpace ℝ d) :
    act (M * N) v = act M (act N v) := by
  simp [act]

theorem transpose_norm (M : RealMatrix d) : ‖Mᵀ‖ = ‖M‖ := by
  have h : Mᴴ = Mᵀ := by ext i j; rfl
  rw [← h]
  exact Matrix.l2_opNorm_conjTranspose M

/-- This is precisely the multicone growth estimate needed for concatenation. -/
structure ProductControl (K : Set (RealMatrix d)) where
  cone : Set (EuclideanSpace ℝ d)
  cone_nonempty : cone.Nonempty
  cone_ne_zero : ∀ v ∈ cone, v ≠ 0
  invCone : ∀ M ∈ K, ∀ v ∈ cone, act M v ∈ cone
  kappa : ℝ
  kappa_pos : 0 < kappa
  kappa_le_one : kappa ≤ 1
  lower : ∀ w : List (RealMatrix d), (∀ M ∈ w, M ∈ K) →
    ∀ v ∈ cone, kappa * ‖w.prod‖ * ‖v‖ ≤ ‖act w.prod v‖
  minNorm : ℝ
  minNorm_pos : 0 < minNorm
  maxNorm : ℝ
  maxNorm_pos : 0 < maxNorm
  members_unit : ∀ M ∈ K, IsUnit M
  members_norm : ∀ M ∈ K, minNorm ≤ ‖M‖ ∧ ‖M‖ ≤ maxNorm

namespace ProductControl

variable {K : Set (RealMatrix d)} (G : ProductControl K)

include G

theorem prod_unit {w : List (RealMatrix d)} (hw : ∀ M ∈ w, M ∈ K) :
    IsUnit w.prod :=
  List.prod_isUnit fun M hM => G.members_unit M (hw M hM)

theorem prod_positive [Nonempty d] {w : List (RealMatrix d)} (hw : ∀ M ∈ w, M ∈ K) : 0 < ‖w.prod‖ :=
  norm_pos_iff.mpr (G.prod_unit hw).ne_zero

theorem prod_invariant {w : List (RealMatrix d)} (hw : ∀ M ∈ w, M ∈ K) {v : EuclideanSpace ℝ d}
    (hv : v ∈ G.cone) : act w.prod v ∈ G.cone := by
  induction w with
  | nil => simpa [act] using hv
  | cons M w ih =>
    rw [List.prod_cons, act_mul]
    exact G.invCone M (hw M (by simp)) _ (ih (fun N hN => hw N (by simp [hN])))

def alpha : ℝ := G.kappa ^ 2

theorem alpha_pos : 0 < G.alpha := pow_pos G.kappa_pos _

theorem alpha_le_one : G.alpha ≤ 1 := by
  unfold alpha
  nlinarith [mul_nonneg G.kappa_pos.le (sub_nonneg.mpr G.kappa_le_one)]

theorem prod_lower {u v : List (RealMatrix d)}
    (hu : ∀ M ∈ u, M ∈ K) (hv : ∀ M ∈ v, M ∈ K) :
    G.alpha * ‖u.prod‖ * ‖v.prod‖ ≤ ‖u.prod * v.prod‖ := by
  obtain ⟨x, hx⟩ := G.cone_nonempty
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr (G.cone_ne_zero x hx)
  have hfirst := G.lower u hu _ (G.prod_invariant hv hx)
  have hsecond := G.lower v hv x hx
  have hup : ‖act (u.prod * v.prod) x‖ ≤ ‖u.prod * v.prod‖ * ‖x‖ :=
    (Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ) (u.prod * v.prod)).le_opNorm x
  rw [act_mul] at hup
  have hstep := mul_le_mul_of_nonneg_left hsecond
    (mul_nonneg G.kappa_pos.le (norm_nonneg u.prod))
  apply (le_of_mul_le_mul_right · hxpos)
  unfold alpha
  calc
    G.kappa ^ 2 * ‖u.prod‖ * ‖v.prod‖ * ‖x‖ =
        G.kappa * ‖u.prod‖ * (G.kappa * ‖v.prod‖ * ‖x‖) := by ring
    _ ≤ G.kappa * ‖u.prod‖ * ‖act v.prod x‖ := hstep
    _ ≤ ‖act u.prod (act v.prod x)‖ := hfirst
    _ ≤ _ := hup

def logDefect : ℝ := -Real.log G.alpha

theorem logDefect_nonneg : 0 ≤ G.logDefect :=
  neg_nonneg.mpr (Real.log_nonpos G.alpha_pos.le G.alpha_le_one)

theorem log_norm_upper [Nonempty d] {u v : List (RealMatrix d)}
    (hu : ∀ M ∈ u, M ∈ K) (hv : ∀ M ∈ v, M ∈ K) :
    Real.log ‖(u ++ v).prod‖ ≤ Real.log ‖u.prod‖ + Real.log ‖v.prod‖ := by
  rw [List.prod_append, ← Real.log_mul (G.prod_positive hu).ne' (G.prod_positive hv).ne']
  exact Real.log_le_log (norm_pos_iff.mpr ((G.prod_unit hu).mul (G.prod_unit hv)).ne_zero)
    (norm_mul_le _ _)

theorem log_norm_lower [Nonempty d] {u v : List (RealMatrix d)}
    (hu : ∀ M ∈ u, M ∈ K) (hv : ∀ M ∈ v, M ∈ K) :
    Real.log ‖u.prod‖ + Real.log ‖v.prod‖ - G.logDefect ≤ Real.log ‖(u ++ v).prod‖ := by
  have h : 0 < G.alpha * ‖u.prod‖ * ‖v.prod‖ :=
    mul_pos (mul_pos G.alpha_pos (G.prod_positive hu)) (G.prod_positive hv)
  have hl := Real.log_le_log h (G.prod_lower hu hv)
  rw [Real.log_mul (mul_ne_zero G.alpha_pos.ne' (G.prod_positive hu).ne')
    (G.prod_positive hv).ne', Real.log_mul G.alpha_pos.ne' (G.prod_positive hu).ne'] at hl
  rw [List.prod_append, logDefect]
  linarith

def cost : ℝ := max |Real.log G.minNorm| |Real.log G.maxNorm| + G.logDefect

theorem cost_nonneg : 0 ≤ G.cost :=
  add_nonneg ((abs_nonneg _).trans (le_max_left _ _)) G.logDefect_nonneg

theorem member_log_bound {M : RealMatrix d} (hM : M ∈ K) :
    |Real.log ‖M‖| ≤ G.cost - G.logDefect := by
  have h := G.members_norm M hM
  have hlow := Real.log_le_log G.minNorm_pos h.1
  have hup := Real.log_le_log (G.minNorm_pos.trans_le h.1) h.2
  unfold cost
  apply abs_le.mpr
  constructor
  · linarith [(neg_le_abs (Real.log G.minNorm)).trans (le_max_left _ |Real.log G.maxNorm|)]
  · linarith [(le_abs_self (Real.log G.maxNorm)).trans (le_max_right |Real.log G.minNorm| _)]


theorem log_prod_bound [Nonempty d] {w : List (RealMatrix d)} (hw : ∀ M ∈ w, M ∈ K) :
    |Real.log ‖w.prod‖| ≤ G.cost * w.length := by
  induction w with
  | nil => simp
  | cons M w ih =>
    have hM : M ∈ K := hw M (by simp)
    have hw' : ∀ N ∈ w, N ∈ K := fun N hN => hw N (by simp [hN])
    have hm := abs_le.mp (G.member_log_bound hM)
    have ht := abs_le.mp (ih hw')
    have hu := G.log_norm_upper (u := [M]) (v := w) (by simpa using hM) hw'
    have hl := G.log_norm_lower (u := [M]) (v := w) (by simpa using hM) hw'
    simp only [List.singleton_append, List.prod_singleton] at hu hl
    apply abs_le.mpr
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    constructor <;> linarith [G.logDefect_nonneg]

variable {A B : Type*}

def matrixPayoff [Nonempty d] (T : A → B → RealMatrix d) (hT : ∀ a b, T a b ∈ K) :
    WordPayoff A B where
  score w := Real.log ‖(w.map (fun r => T r.1 r.2)).prod‖
  zero_score := by simp
  cost := G.cost
  cost_nonneg := G.cost_nonneg
  defect := G.logDefect
  defect_nonneg := G.logDefect_nonneg
  bound w := by
    have hmap : ∀ M ∈ w.map (fun r => T r.1 r.2), M ∈ K := by
      intro M hM
      obtain ⟨⟨a, b⟩, _, rfl⟩ := List.mem_map.mp hM
      exact hT a b
    simpa using G.log_prod_bound hmap
  join_upper u v := by
    rw [List.map_append]
    apply G.log_norm_upper
    · intro M hM
      obtain ⟨⟨a, b⟩, _, rfl⟩ := List.mem_map.mp hM
      exact hT a b
    · intro M hM
      obtain ⟨⟨a, b⟩, _, rfl⟩ := List.mem_map.mp hM
      exact hT a b
  join_lower u v := by
    rw [List.map_append]
    apply G.log_norm_lower
    · intro M hM
      obtain ⟨⟨a, b⟩, _, rfl⟩ := List.mem_map.mp hM
      exact hT a b
    · intro M hM
      obtain ⟨⟨a, b⟩, _, rfl⟩ := List.mem_map.mp hM
      exact hT a b

end ProductControl

end

end DominatedMatrixGames
