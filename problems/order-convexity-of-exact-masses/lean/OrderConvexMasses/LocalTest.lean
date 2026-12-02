import OrderConvexMasses.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A trace budget and one local test
-/

open scoped ComplexOrder MatrixOrder

namespace OrderConvexMasses

open Matrix

variable {n : Type*} [Fintype n]

/-- The two-site trace-budget model, with one local test at the first site. -/
def TwoSite (H : Matrix n n ℂ) (T c : ℝ) : Set (Matrix n n ℂ) :=
  {A | 0 ≤ A ∧ ∃ B : Matrix n n ℂ, 0 ≤ B ∧ budget A + budget B = T ∧ pair H A = c}

theorem twoSite_iff {A H : Matrix n n ℂ} (i : n) (T c : ℝ) :
    A ∈ TwoSite H T c ↔ 0 ≤ A ∧ budget A ≤ T ∧ pair H A = c := by
  constructor
  · rintro ⟨hA, B, hB, hs, hp⟩
    exact ⟨hA, by linarith [budget_nonneg hB], hp⟩
  · rintro ⟨hA, hT, hp⟩
    classical
    let B : Matrix n n ℂ := Matrix.diagonal (Pi.single i ((T - budget A : ℝ) : ℂ))
    have hB : 0 ≤ B := by
      apply Matrix.PosSemidef.nonneg
      apply Matrix.PosSemidef.diagonal
      intro j
      by_cases h : j = i
      · subst j
        simpa [B] using (RCLike.nonneg_iff.mpr
          ⟨sub_nonneg.mpr hT, Complex.ofReal_im (T - budget A)⟩ :
            0 ≤ ((T - budget A : ℝ) : ℂ))
      · simp [h]
    have hb : budget B = T - budget A := by simp [budget, B, Matrix.trace_diagonal, Pi.single_apply]
    exact ⟨hA, B, hB, by rw [hb]; ring, hp⟩

theorem pair_mono {H A B : Matrix n n ℂ} (hH : H.PosSemidef) (hab : A ≤ B) :
    pair H A ≤ pair H B := by
  have ht := pair_nonneg_of_nonneg hH (Matrix.le_iff.mp hab)
  rw [show B = A + (B - A) by abel, pair_add]
  linarith

theorem budget_mono {A B : Matrix n n ℂ} (hab : A ≤ B) : budget A ≤ budget B := by
  have ht := budget_nonneg (show 0 ≤ B - A from (Matrix.le_iff.mp hab).nonneg)
  rw [show B = A + (B - A) by abel, budget_add]
  linarith

theorem twoSite_orderConvex_of_semidefinite {H : Matrix n n ℂ} (i : n) (T c : ℝ)
    (hH : H.PosSemidef ∨ (-H).PosSemidef) : OrderConvex (TwoSite H T c) := by
  intro A B X hA hB hax hxb
  obtain ⟨ha, _, hpa⟩ := (twoSite_iff i T c).mp hA
  obtain ⟨_, hb, hpb⟩ := (twoSite_iff i T c).mp hB
  refine (twoSite_iff i T c).mpr ⟨ha.trans hax, (budget_mono hxb).trans hb, ?_⟩
  rcases hH with hH | hH
  · exact le_antisymm (hpb ▸ pair_mono hH hxb) (hpa ▸ pair_mono hH hax)
  · have h₁ := pair_mono hH hax
    have h₂ := pair_mono hH hxb
    simp only [pair_neg_test] at h₁ h₂
    linarith

omit [Fintype n] in
/-- Positive rescaling keeps the increment an outer product. -/
theorem outer_scale (u : n → ℂ) (r : ℝ) (hr : 0 ≤ r) :
    outer (Real.sqrt r • u) = r • outer u := by
  ext i j
  simp only [outer, vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, Complex.real_smul,
    Pi.star_apply, star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [show (↑r : ℂ) = (↑(Real.sqrt r) : ℂ) * ↑(Real.sqrt r) by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]]
  ring

theorem pair_im_eq_zero {H A : Matrix n n ℂ} (hH : H.IsHermitian) (hA : A.IsHermitian) :
    (H * A).trace.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (H * A).trace = (H * A).trace
  rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, hH.eq, trace_mul_comm]

theorem positive_of_outer_nonneg {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (h : ∀ u, 0 ≤ pair H (outer u)) : H.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH
  intro u
  have htrace : (H * outer u).trace = star u ⬝ᵥ (H *ᵥ u) := by
    simp [outer, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  rw [← htrace]
  exact RCLike.nonneg_iff.mpr ⟨h u,
    pair_im_eq_zero hH ((posSemidef_vecMulVec_self_star u).isHermitian)⟩

/-- A feasible mass with trace slack permits a failed rank-one increment for an indefinite test. -/
theorem twoSite_failure_of_slack {H A : Matrix n n ℂ} {T c : ℝ} (i : n)
    (hA : A ∈ TwoSite H T c) (hT : budget A < T) (hH : H.IsHermitian)
    (hp : ¬ H.PosSemidef) (hn : ¬ (-H).PosSemidef) :
    ¬ OrderConvex (TwoSite H T c) := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, pair H (outer u) < 0 := by
    by_contra! h
    exact hp (positive_of_outer_nonneg hH h)
  obtain ⟨v, hv⟩ : ∃ v, 0 < pair H (outer v) := by
    by_contra! h
    exact hn (positive_of_outer_nonneg hH.neg (fun v ↦ by simpa using h v))
  let p := pair H (outer v)
  let q := -pair H (outer u)
  have hp' : 0 < p := hv
  have hq' : 0 < q := neg_pos.mpr hu
  let C := p • outer u + q • outer v
  have hC : 0 ≤ C := by
    dsimp only [C]
    rw [← outer_scale u p hp'.le, ← outer_scale v q hq'.le]
    exact add_nonneg (outer_nonneg _) (outer_nonneg _)
  have hpairC : pair H C = 0 := by
    dsimp [C, p, q]
    rw [pair_add, pair_smul, pair_smul]
    ring
  let r := (T - budget A) / (1 + budget C)
  have hr : 0 < r := div_pos (sub_pos.mpr hT) (by linarith [budget_nonneg hC])
  let D := (r * p) • outer u
  let E := (r * q) • outer v
  have hD : 0 ≤ D := by
    dsimp only [D]
    rw [← outer_scale u (r * p) (mul_pos hr hp').le]
    exact outer_nonneg _
  have hE : 0 ≤ E := by
    dsimp only [E]
    rw [← outer_scale v (r * q) (mul_pos hr hq').le]
    exact outer_nonneg _
  have hDE : D + E = r • C := by simp only [D, E, C, smul_add, mul_smul]
  have htr : budget (D + E) ≤ T - budget A := by
    rw [hDE, budget_smul]
    have hdiv := div_mul_cancel₀ (T - budget A) (by linarith [budget_nonneg hC] :
      1 + budget C ≠ 0)
    change r * (1 + budget C) = T - budget A at hdiv
    linarith
  obtain ⟨hAn, _, hAc⟩ := (twoSite_iff i T c).mp hA
  have htop : A + (D + E) ∈ TwoSite H T c := by
    refine (twoSite_iff i T c).mpr ⟨add_nonneg hAn (add_nonneg hD hE), ?_, ?_⟩
    · rw [budget_add]
      linarith
    · simp [hDE, hpairC, hAc]
  intro h
  have ha : A ≤ A + D := le_add_of_nonneg_right hD
  have hb : A + D ≤ A + (D + E) := by
    rw [← add_assoc]
    exact le_add_of_nonneg_right hE
  have hm := h hA htop ha hb
  have he := ((twoSite_iff i T c).mp hm).2.2
  rw [pair_add, hAc, show D = (r * p) • outer u by rfl, pair_smul] at he
  exact (mul_ne_zero (mul_pos hr hp').ne' hu.ne) (by linarith)

theorem twoSite_failure_of_indefinite {H : Matrix n n ℂ} {T : ℝ} (i : n)
    (hT : 0 < T) (hH : H.IsHermitian) (hp : ¬ H.PosSemidef) (hn : ¬ (-H).PosSemidef) :
    ¬ OrderConvex (TwoSite H T 0) := by
  have hzero : (0 : Matrix n n ℂ) ∈ TwoSite H T 0 :=
    (twoSite_iff i T 0).mpr ⟨le_rfl, by simpa using hT.le, pair_zero H⟩
  exact twoSite_failure_of_slack i hzero (by simpa using hT) hH hp hn

theorem twoSite_orderConvex_iff {H : Matrix n n ℂ} {T : ℝ} (i : n)
    (hT : 0 < T) (hH : H.IsHermitian) :
    OrderConvex (TwoSite H T 0) ↔ H.PosSemidef ∨ (-H).PosSemidef := by
  classical
  constructor
  · intro h
    by_contra! hn
    exact twoSite_failure_of_indefinite i hT hH hn.1 hn.2 h
  · exact twoSite_orderConvex_of_semidefinite i T 0

end OrderConvexMasses
