import DominatedMatrixGames.LogQuasiProduct
import DominatedMatrixGames.SingularDirections
import DominatedMatrixGames.UniformBounds

namespace DominatedMatrixGames

open Set ContinuousLinearMap InnerProductSpace
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

private abbrev op (A : RealMatrix d) : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d :=
  Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ) A

/-- The literal exponential first-gap hypothesis on every nonempty word, using Mathlib's zero-based
singular values and the Euclidean norm of the original model. -/
def JointOneDomination (K : Set (RealMatrix d)) : Prop :=
  ∃ D > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ w : List (RealMatrix d),
    w ≠ [] → (∀ M ∈ w, M ∈ K) →
    (op w.prod).toLinearMap.singularValues 1 ≤
      D * θ ^ w.length * (op w.prod).toLinearMap.singularValues 0

private theorem abs_logDiff_le {x y b : ℝ} (hb : 0 < b) (hx : b ≤ x) (hy : b ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / b := by
  wlog hxy : y ≤ x generalizing x y
  · simpa only [abs_sub_comm] using this hy hx (le_of_not_ge hxy)
  have hx' := hb.trans_le hx
  have hy' := hb.trans_le hy
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy' hxy)),
    abs_of_nonneg (sub_nonneg.mpr hxy), ← Real.log_div hx'.ne' hy'.ne']
  calc
    Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx' hy')
    _ = (x - y) / y := by rw [sub_div, div_self hy'.ne']
    _ ≤ (x - y) / b := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hb hy

set_option maxHeartbeats 1000000 in
-- This proof transports the finite-dimensional singular-value data to matrices through an
-- isometric algebra equivalence and telescopes the resulting geometric bound.
/-- Joint one-domination implies uniform quasi-multiplicativity on the original compact family.
The proof compares norm increments by successive right extensions, then sums a geometric series. -/
theorem quasiProduct_of_jointOneDomination {K : Set (RealMatrix d)}
    (hK : IsCompact K) (hne : K.Nonempty) (hu : ∀ M ∈ K, IsUnit M)
    (hdom : JointOneDomination K) :
    ∃ α > 0, α ≤ 1 ∧ ∀ p q : List (RealMatrix d),
      (∀ M ∈ p, M ∈ K) → (∀ M ∈ q, M ∈ K) →
      α * ‖p.prod‖ * ‖q.prod‖ ≤ ‖p.prod * q.prod‖ := by
  classical
  obtain ⟨D, hD, θ, ⟨hθ, hθ₁⟩, hgap⟩ := hdom
  obtain ⟨m, hm, L, hL, hround⟩ := exists_uniform_product_bounds hK hne hu
  have hPpos (p : List (RealMatrix d)) (hp : ∀ M ∈ p, M ∈ K) : 0 < ‖p.prod‖ :=
    norm_pos_iff.mpr (List.prod_isUnit fun M hM ↦ hu M (hp M hM)).ne_zero
  let P : List (RealMatrix d) → Prop := fun p ↦ p ≠ [] ∧ ∀ M ∈ p, M ∈ K
  have hdata (p : {p : List (RealMatrix d) // P p}) :
      ∃ e f : EuclideanSpace ℝ d, ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ op p.1.prod e = ‖p.1.prod‖ • f ∧
        ‖‖p.1.prod‖⁻¹ • op p.1.prod - rankOne ℝ f e‖ ≤ D * θ ^ p.1.length := by
    have he : 0 < Module.finrank ℝ (EuclideanSpace ℝ d) := by
      simpa only [finrank_euclideanSpace] using (Fintype.card_pos (α := d))
    have hp : op p.1.prod ≠ 0 := norm_pos_iff.mp (hPpos p p.prop.2)
    exact normalized_opNorm_gap_rankOne _ hp he (hgap p p.prop.1 p.prop.2)
  choose e f he hf htop herr using hdata
  have hpos (p : {p : List (RealMatrix d) // P p}) : op p.1.prod ≠ 0 :=
    norm_pos_iff.mp (hPpos p p.prop.2)
  have hinc (C : RealMatrix d) (p : {p : List (RealMatrix d) // P p}) :
      |‖C * p.1.prod‖ / ‖p.1.prod‖ - ‖act C (f p)‖| ≤ ‖C‖ * (D * θ ^ p.1.length) := by
    simpa only [← map_mul, ← Matrix.cstar_norm_def, act] using
      norm_increment_of_rankOne_approx (hpos p) (op C) (he p) (herr p)
  let J := 2 * (L / m) * D
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let extend (p : {p : List (RealMatrix d) // P p}) (q : List (RealMatrix d))
      (hq : ∀ M ∈ q, M ∈ K) : {p : List (RealMatrix d) // P p} :=
    ⟨p.1 ++ q, by
      refine ⟨fun h ↦ p.prop.1 (List.append_eq_nil_iff.mp h).1, fun M hM ↦ ?_⟩
      exact (List.mem_append.mp hM).elim (p.prop.2 M) (hq M)⟩
  have hsingle (p : {p : List (RealMatrix d) // P p}) (B : RealMatrix d) (hB : B ∈ K)
      (C : RealMatrix d) :
      |‖act C (f (extend p [B] (by simpa using hB)))‖ - ‖act C (f p)‖| ≤
        ‖C‖ * (J * θ ^ p.1.length) := by
    let q := extend p [B] (by simpa using hB)
    have hprod : q.1.prod = p.1.prod * B := by simp [q, extend]
    have hT : (op p.1.prod) * (op B) = op q.1.prod := by
      rw [hprod]
      exact (map_mul (Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ)) p.1.prod B).symm
    have hB₀ : op p.1.prod * op B ≠ 0 := by rw [hT]; exact hpos q
    have hB₁ : (op p.1.prod * op B) (e q) = ‖op p.1.prod * op B‖ • f q := by
      rw [hT]
      exact htop q
    obtain ⟨s, hs, hn⟩ := append_singularDirection_alignment (hpos p) hB₀ (hf p) (he q)
      (hf q) hB₁ (herr p)
    have hmB : m * ‖p.1.prod‖ ≤ ‖q.1.prod‖ := by
      rw [hprod]
      exact ((hround B hB).2 p.1.prod).2
    have hqpos := hPpos q q.prop.2
    have hfrac : ‖p.1.prod‖ / ‖q.1.prod‖ ≤ m⁻¹ := by
      apply (div_le_iff₀ hqpos).mpr
      rw [inv_mul_eq_div]
      exact (le_div_iff₀ hm).mpr (by simpa only [mul_comm m] using hmB)
    rw [hT, ← Matrix.cstar_norm_def, ← Matrix.cstar_norm_def, ← Matrix.cstar_norm_def] at hn
    have hbnd : 2 * (‖p.1.prod‖ / ‖q.1.prod‖) * (D * θ ^ p.1.length) * ‖B‖
        ≤ J * θ ^ p.1.length := by
      calc
        _ ≤ 2 * m⁻¹ * (D * θ ^ p.1.length) * L := by gcongr; exact (hround B hB).1
        _ = _ := by dsimp [J]; ring
    exact norm_expansion_diff_of_signed_alignment (op C) hs (hn.trans hbnd)
  have hmany (p : {p : List (RealMatrix d) // P p}) (q : List (RealMatrix d))
      (hq : ∀ M ∈ q, M ∈ K) (C : RealMatrix d) :
      |‖act C (f (extend p q hq))‖ - ‖act C (f p)‖| ≤
        ‖C‖ * (J * θ ^ p.1.length * ∑ i ∈ Finset.range q.length, θ ^ i) := by
    induction q using List.reverseRecOn with
    | nil => simp [extend]
    | append_singleton q B ih =>
      have hq₀ : ∀ M ∈ q, M ∈ K := fun M hM ↦ hq M (List.mem_append_left _ hM)
      have hB : B ∈ K := hq B (by simp)
      let pq := extend p q hq₀
      have hEq : extend pq [B] (by simpa using hB) = extend p (q ++ [B]) hq := by
        apply Subtype.ext
        simp [pq, extend]
      have hstep := hsingle pq B hB C
      rw [hEq] at hstep
      have hlen : pq.1.length = p.1.length + q.length := by simp [pq, extend]
      rw [hlen, pow_add] at hstep
      have hprev := ih hq₀
      have hsum : ‖act C (f (extend p (q ++ [B]) hq))‖ - ‖act C (f p)‖ =
          (‖act C (f (extend p (q ++ [B]) hq))‖ - ‖act C (f pq)‖) +
            (‖act C (f pq)‖ - ‖act C (f p)‖) := by ring
      rw [hsum, List.length_append, List.length_singleton, Finset.sum_range_succ]
      have htriangle := (abs_add_le _ _).trans (add_le_add hstep hprev)
      exact htriangle.trans_eq (by ring)
  let T := 2 * L * D + L * J / (1 - θ)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hgeom (n : ℕ) : (∑ i ∈ Finset.range n, θ ^ i) ≤ 1 / (1 - θ) := by
    apply (le_div_iff₀ (sub_pos.mpr hθ₁)).mpr
    rw [geom_sum_mul_of_le_one hθ₁.le]
    linarith [pow_nonneg hθ.le n]
  have hratio (C : RealMatrix d) (hC : C ∈ K) (p q : List (RealMatrix d))
      (hp : P p) (hq : ∀ M ∈ q, M ∈ K) :
      |‖C * (p.prod * q.prod)‖ / ‖p.prod * q.prod‖ - ‖C * p.prod‖ / ‖p.prod‖| ≤
        T * θ ^ p.length := by
    let pp : {p : List (RealMatrix d) // P p} := ⟨p, hp⟩
    let pq := extend pp q hq
    have hpq : pq.1.prod = p.prod * q.prod := by simp [pq, pp, extend]
    have hlen : pq.1.length = p.length + q.length := by simp [pq, pp, extend]
    let a := ‖C * (p.prod * q.prod)‖ / ‖p.prod * q.prod‖
    let b := ‖C * p.prod‖ / ‖p.prod‖
    let x := ‖act C (f pq)‖
    let y := ‖act C (f pp)‖
    have hax : |a - x| ≤ L * (D * θ ^ p.length) := by
      have h₁ := hinc C pq
      rw [hpq, hlen, pow_add] at h₁
      refine h₁.trans ?_
      have hpow : θ ^ q.length ≤ 1 := pow_le_one₀ hθ.le hθ₁.le
      gcongr
      · exact (hround C hC).1
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (pow_nonneg hθ.le _)
    have hyb : |y - b| ≤ L * (D * θ ^ p.length) := by
      rw [abs_sub_comm]
      exact (hinc C pp).trans (mul_le_mul_of_nonneg_right (hround C hC).1 (by positivity))
    have hxy : |x - y| ≤ L * (J * θ ^ p.length * (1 / (1 - θ))) := by
      apply (hmany pp q hq C).trans
      gcongr
      · exact (hround C hC).1
      · exact hgeom _
    change |a - b| ≤ _
    rw [show a - b = (a - x) + (x - y) + (y - b) by ring]
    have hs := add_le_add ((abs_add_le _ _).trans (add_le_add hax hxy)) hyb
    refine (abs_add_le _ _).trans (hs.trans_eq ?_)
    dsimp [T]
    ring
  let Dlog := T / m + L / m
  have hDlog : 0 ≤ Dlog := by dsimp [Dlog]; positivity
  have hstep (C : RealMatrix d) (hC : C ∈ K) (p q : List (RealMatrix d))
      (hp : ∀ M ∈ p, M ∈ K) (hq : ∀ M ∈ q, M ∈ K) :
      |(Real.log ‖C * p.prod * q.prod‖ - Real.log ‖p.prod * q.prod‖) -
        (Real.log ‖C * p.prod‖ - Real.log ‖p.prod‖)| ≤ Dlog * θ ^ p.length := by
    have hpp := hPpos p hp
    have hpq := hPpos (p ++ q) (fun M hM ↦ (List.mem_append.mp hM).elim (hp M) (hq M))
    rw [List.prod_append] at hpq
    have hleft (R : RealMatrix d) (hR : 0 < ‖R‖) : m ≤ ‖C * R‖ / ‖R‖ :=
      (le_div_iff₀ hR).mpr ((hround C hC).2 R).1
    have hright (R : RealMatrix d) (hR : 0 < ‖R‖) : ‖C * R‖ / ‖R‖ ≤ L := by
      apply (div_le_iff₀ hR).mpr
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hround C hC).1 hR.le)
    let a := ‖C * (p.prod * q.prod)‖ / ‖p.prod * q.prod‖
    let b := ‖C * p.prod‖ / ‖p.prod‖
    have ha : m ≤ a := hleft _ hpq
    have hb : m ≤ b := hleft _ hpp
    have hn₁ : 0 < ‖C * (p.prod * q.prod)‖ :=
      (mul_pos hm hpq).trans_le ((hround C hC).2 _).1
    have hn₂ : 0 < ‖C * p.prod‖ :=
      (mul_pos hm hpp).trans_le ((hround C hC).2 _).1
    rw [mul_assoc, ← Real.log_div hn₁.ne' hpq.ne', ← Real.log_div hn₂.ne' hpp.ne']
    change |Real.log a - Real.log b| ≤ _
    refine (abs_logDiff_le hm ha hb).trans ?_
    by_cases hnil : p = []
    · have hab : |a - b| ≤ L := abs_le.mpr ⟨by linarith [hright p.prod hpp],
        by linarith [hright (p.prod * q.prod) hpq]⟩
      simp only [hnil, List.length_nil, pow_zero, mul_one]
      exact (div_le_div_of_nonneg_right hab hm.le).trans (by
        dsimp [Dlog]
        linarith [div_nonneg hT hm.le])
    · have hab := hratio C hC p q ⟨hnil, hp⟩ hq
      calc
        _ ≤ (T * θ ^ p.length) / m := div_le_div_of_nonneg_right hab hm.le
        _ ≤ Dlog * θ ^ p.length := by
          dsimp [Dlog]
          rw [show (T * θ ^ p.length) / m = (T / m) * θ ^ p.length by ring]
          gcongr
          linarith [div_nonneg hL.le hm.le]
  refine ⟨Real.exp (-Dlog / (1 - θ)), Real.exp_pos _,
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hDlog)
      (sub_nonneg.mpr hθ₁.le)), ?_⟩
  exact quasiProduct_of_logIncrement hu hDlog hθ.le hθ₁ hstep

end

end DominatedMatrixGames
