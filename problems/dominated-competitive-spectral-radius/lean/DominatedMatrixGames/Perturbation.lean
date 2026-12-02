import DominatedMatrixGames.Products
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace DominatedMatrixGames

noncomputable section

open Set
open scoped Matrix Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem log_sub_le {x y c : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    Real.log x - Real.log y ≤ |x - y| / c := by
  have hx' := hc.trans_le hx
  have hy' := hc.trans_le hy
  by_cases h : x ≤ y
  · exact (sub_nonpos.mpr (Real.log_le_log hx' h)).trans (div_nonneg (abs_nonneg _) hc.le)
  · have hxy : y ≤ x := (lt_of_not_ge h).le
    rw [abs_of_nonneg (sub_nonneg.mpr hxy), ← Real.log_div hx'.ne' hy'.ne']
    calc
      Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx' hy')
      _ = (x - y) / y := by rw [sub_div, div_self hy'.ne']
      _ ≤ (x - y) / c := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hc hy

private theorem log_abs_sub_le {x y c : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / c := by
  refine abs_le.mpr ⟨?_, log_sub_le hc hx hy⟩
  have h := log_sub_le hc hy hx
  rw [abs_sub_comm y x] at h
  linarith

theorem transpose_reverse_product (w : List (RealMatrix d)) :
    (w.reverse.map Matrix.transpose).prod = w.prodᵀ := by
  induction w with
  | nil => simp
  | cons M w ih =>
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_nil, mul_one, List.prod_cons, Matrix.transpose_mul, ih]

theorem transpose_reverse_norm (w : List (RealMatrix d)) :
    ‖(w.reverse.map Matrix.transpose).prod‖ = ‖w.prod‖ := by
  rw [transpose_reverse_product, transpose_norm]

theorem round_dist_le (a a' b b' : RealMatrix d) :
    ‖a * b - a' * b'‖ ≤ ‖a - a'‖ * ‖b‖ + ‖a'‖ * ‖b - b'‖ := by
  have h : a * b - a' * b' = (a - a') * b + a' * (b - b') := by
    rw [sub_mul, mul_sub]
    abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

namespace ProductControl

variable {K : Set (RealMatrix d)} (G : ProductControl K)

def replacementScale : ℝ := G.alpha ^ 2 * G.minNorm

theorem replacementScale_pos : 0 < G.replacementScale :=
  mul_pos (pow_pos G.alpha_pos _) G.minNorm_pos

theorem context_lower {u v : List (RealMatrix d)} (hu : ∀ M ∈ u, M ∈ K)
    (hv : ∀ M ∈ v, M ∈ K) {M : RealMatrix d} (hM : M ∈ K) :
    G.replacementScale * ‖u.prod‖ * ‖v.prod‖ ≤ ‖u.prod * M * v.prod‖ := by
  have hM' : ∀ N ∈ [M], N ∈ K := by simpa using hM
  have hjoin : ∀ N ∈ u ++ [M], N ∈ K := by
    intro N hN
    exact (List.mem_append.mp hN).elim (hu N) (hM' N)
  have hfirst := G.prod_lower hu hM'
  have hsecond := G.prod_lower hjoin hv
  simp only [List.prod_append, List.prod_singleton] at hfirst hsecond
  calc
    G.replacementScale * ‖u.prod‖ * ‖v.prod‖ =
        G.alpha * (G.alpha * ‖u.prod‖ * G.minNorm) * ‖v.prod‖ := by
          unfold replacementScale
          ring
    _ ≤ G.alpha * (G.alpha * ‖u.prod‖ * ‖M‖) * ‖v.prod‖ := by
      gcongr
      · exact G.alpha_pos.le
      · exact mul_nonneg G.alpha_pos.le (norm_nonneg _)
      · exact (G.members_norm M hM).1
    _ ≤ G.alpha * ‖u.prod * M‖ * ‖v.prod‖ := by
      gcongr
      exact G.alpha_pos.le
    _ ≤ _ := hsecond

/-- The effect of replacing one round is independent of its context length. -/
theorem one_factor [Nonempty d] {u v : List (RealMatrix d)} (hu : ∀ M ∈ u, M ∈ K)
    (hv : ∀ M ∈ v, M ∈ K) {M N : RealMatrix d} (hM : M ∈ K) (hN : N ∈ K) :
    |Real.log ‖u.prod * M * v.prod‖ - Real.log ‖u.prod * N * v.prod‖| ≤
      ‖M - N‖ / G.replacementScale := by
  have hr := mul_pos (mul_pos G.replacementScale_pos (G.prod_positive hu)) (G.prod_positive hv)
  have hd : u.prod * M * v.prod - u.prod * N * v.prod =
      u.prod * (M - N) * v.prod := by rw [mul_sub, sub_mul]
  have hnorm : |‖u.prod * M * v.prod‖ - ‖u.prod * N * v.prod‖| ≤
      ‖u.prod‖ * ‖M - N‖ * ‖v.prod‖ := calc
    _ ≤ ‖u.prod * M * v.prod - u.prod * N * v.prod‖ := abs_norm_sub_norm_le _ _
    _ = ‖u.prod * (M - N) * v.prod‖ := by rw [hd]
    _ ≤ _ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg v.prod))
  apply (log_abs_sub_le hr (G.context_lower hu hv hM) (G.context_lower hu hv hN)).trans
  apply (div_le_iff₀ hr).2
  calc
    _ ≤ ‖u.prod‖ * ‖M - N‖ * ‖v.prod‖ := hnorm
    _ = _ := by field_simp [G.replacementScale_pos.ne']

private theorem paired_mem_left {δ : ℝ} {w w' : List (RealMatrix d)}
    (h : List.Forall₂ (fun M N => M ∈ K ∧ N ∈ K ∧ ‖M - N‖ ≤ δ) w w') :
    ∀ M ∈ w, M ∈ K := by
  induction h with
  | nil => simp
  | cons hp _ ih =>
    intro M hm
    exact (List.mem_cons.mp hm).elim (fun he => he.symm ▸ hp.1) (ih M)

theorem replace_words [Nonempty d] {δ : ℝ} {w w' : List (RealMatrix d)}
    (h : List.Forall₂ (fun M N => M ∈ K ∧ N ∈ K ∧ ‖M - N‖ ≤ δ) w w')
    {u : List (RealMatrix d)} (hu : ∀ M ∈ u, M ∈ K) :
    |Real.log ‖(u ++ w).prod‖ - Real.log ‖(u ++ w').prod‖| ≤
      w.length * (δ / G.replacementScale) := by
  induction h generalizing u with
  | nil => simp
  | @cons M N w w' hp ht ih =>
    have hw := paired_mem_left ht
    have hu' : ∀ X ∈ u ++ [N], X ∈ K := by
      intro X hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hu X hx
      · simpa only [List.mem_singleton.mp hx] using hp.2.1
    have hone := (G.one_factor hu hw hp.1 hp.2.1).trans
      (div_le_div_of_nonneg_right hp.2.2 G.replacementScale_pos.le)
    have htail := ih hu'
    have hprod (X : RealMatrix d) (s : List (RealMatrix d)) :
        u.prod * X * s.prod = (u ++ X :: s).prod := by
      simp only [List.prod_append, List.prod_cons, mul_assoc]
    simp only [hprod] at hone
    simp only [List.append_assoc, List.singleton_append] at htail
    calc
      _ ≤ |Real.log ‖(u ++ M :: w).prod‖ - Real.log ‖(u ++ N :: w).prod‖| +
          |Real.log ‖(u ++ N :: w).prod‖ - Real.log ‖(u ++ N :: w').prod‖| :=
        abs_sub_le _ _ _
      _ ≤ δ / G.replacementScale + w.length * (δ / G.replacementScale) :=
        add_le_add hone htail
      _ = _ := by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

variable {A B A' B' : Type*} [Nonempty A] [Nonempty B] [Nonempty A'] [Nonempty B']

theorem matrixRate_comparison [Nonempty d] (T : A → B → RealMatrix d) (T' : A' → B' → RealMatrix d)
    (hT : ∀ a b, T a b ∈ K) (hT' : ∀ a b, T' a b ∈ K)
    {R : A → A' → Prop} {S : B → B' → Prop} (ha : Matches R) (hb : Matches S)
    {δ : ℝ} (hδ : ∀ a a' b b', R a a' → S b b' → ‖T a b - T' a' b'‖ ≤ δ) :
    |(G.matrixPayoff T hT).rate - (G.matrixPayoff T' hT').rate| ≤
      δ / G.replacementScale := by
  apply paired_rate_abs_le _ _ ha hb
  intro w w' hw
  have hprod : List.Forall₂ (fun M N => M ∈ K ∧ N ∈ K ∧ ‖M - N‖ ≤ δ)
      (w.map (fun r => T r.1 r.2)) (w'.map (fun r => T' r.1 r.2)) := by
    induction hw with
    | nil => exact .nil
    | @cons r r' w w' h _ ih =>
      exact .cons ⟨hT _ _, hT' _ _, hδ _ _ _ _ h.1 h.2⟩ ih
  simpa [matrixPayoff] using G.replace_words hprod (u := []) (by simp)

end ProductControl

end

end DominatedMatrixGames
