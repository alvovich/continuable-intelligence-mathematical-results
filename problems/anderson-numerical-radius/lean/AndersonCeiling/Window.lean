import AndersonCeiling.Limit
import AndersonCeiling.Toeplitz

/-!
# Long windows with small defect do not exist

Without an isometric orbit with the moments `w ^ j` the energy of a tail is controlled by its first
term.
-/

set_option autoImplicit false

namespace AndersonCeiling

open Finset Filter
open scoped Topology InnerProductSpace

/-- An orbit of `A` of norm one on which the adjoint is the inverse, with the prescribed moments. -/
def IsCeilingOrbit {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : V →L[ℝ] V) (w : ℝ) (m : ℕ) (x : ℕ → V) : Prop :=
  (∀ t, ‖x t‖ = 1) ∧ (∀ t, x (t + 1) = A (x t)) ∧
    (∀ t, (ContinuousLinearMap.adjoint A) (x (t + 1)) = x t) ∧
    ∀ j, j ≤ m → ⟪x j, x 0⟫_ℝ = w ^ j

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
theorem exists_subseq [ProperSpace V] (c : ℝ) (x : ℕ → ℕ → V) (hx : ∀ i s, ‖x i s‖ ≤ c ^ s) :
    ∃ (z : ℕ → V) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ s, Tendsto (fun i => x (φ i) s) atTop (𝓝 (z s)) := by
  have hcomp : IsCompact (Set.pi Set.univ fun s : ℕ => Metric.closedBall (0 : V) (c ^ s)) :=
    isCompact_univ_pi fun s => isCompact_closedBall _ _
  obtain ⟨z, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := x) (fun i s _ => by
    rw [mem_closedBall_zero_iff]; exact hx i s)
  exact ⟨z, φ, hφ, fun s => (tendsto_pi_nhds.1 hlim) s⟩

variable [CompleteSpace V]

theorem defect_smul (A : V →L[ℝ] V) (c : ℝ) (x : ℕ → V) (t : ℕ) :
    defect A (fun s => c • x s) t = c • defect A x t := by
  simp only [defect, map_smul, smul_sub]
  rw [smul_comm]

theorem tendsto_defect (A : V →L[ℝ] V) (x : ℕ → ℕ → V) (z : ℕ → V)
    (h : ∀ s, Tendsto (fun i => x i s) atTop (𝓝 (z s))) (t : ℕ) :
    Tendsto (fun i => defect A (x i) t) atTop (𝓝 (defect A z t)) := by
  unfold defect
  exact (((h (t + 1)).const_smul _).sub ((A.continuous.tendsto _).comp (h t))).sub
    (((ContinuousLinearMap.adjoint A).continuous.tendsto _).comp (h (t + 2)))

/-- The limit of windows with vanishing defect is an orbit. -/
theorem exists_orbit_of_limit {A : V →L[ℝ] V} (hA : Contr A) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {m : ℕ} (y : ℕ → ℕ → V) (z : ℕ → V)
    (hlim : ∀ s, Tendsto (fun i => y i s) atTop (𝓝 (z s)))
    (hR : ∀ i, Relations A w m (y i)) (hMem : ∀ i, Member A w m (y i))
    (hd : ∀ t, defect A z t = 0) (h0 : ‖z 0‖ = 1) (h1 : ‖z 1‖ = 1) :
    ∃ x, IsCeilingOrbit A w m x := by
  have hAlim : ∀ s, Tendsto (fun i => A (y i s)) atTop (𝓝 (A (z s))) := fun s =>
    (A.continuous.tendsto _).comp (hlim s)
  have hRz : Relations A w m z := by
    intro s j hj
    have l1 : Tendsto (fun i => ⟪y i (s + j + 1), A (y i s)⟫_ℝ) atTop
        (𝓝 ⟪z (s + j + 1), A (z s)⟫_ℝ) := (hlim _).inner (hAlim s)
    have l2 : Tendsto (fun i => w ^ j * ‖y i (s + j + 1)‖ ^ 2) atTop
        (𝓝 (w ^ j * ‖z (s + j + 1)‖ ^ 2)) := (((hlim _).norm).pow 2).const_mul _
    refine tendsto_nhds_unique l1 (l2.congr fun i => ?_)
    rw [hR i s j hj]
  obtain ⟨hn, hband⟩ := gram_band hA hRz hd h0 h1
  -- the Gram band from index one on
  have hgram : ∀ a d, d ≤ m → ⟪z (a + d + 1), z (a + 1)⟫_ℝ = w ^ d := by
    intro a d hdm
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · rw [add_zero, real_inner_self_eq_norm_sq, hn]; simp
    · obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      have := (hband d hdm a).1
      have e1 : a + (d + 1) + 1 = a + d + 2 := by omega
      rw [e1, this]
  have hsecond : ∀ a d, d + 1 ≤ m → ⟪z (a + 1), A (z (a + d + 1))⟫_ℝ = w ^ (d + 1) :=
    fun a d hdm => (hband d hdm a).2
  have hfirst : ∀ b j, j ≤ m → ⟪z (b + j + 1), A (z b)⟫_ℝ = w ^ j := by
    intro b j hj
    rw [hRz b j hj, hn]; ring
  -- one step of the orbit
  have hstep : ∀ s, m + 1 ≤ s → z (s + 1) = A (z s) := by
    intro s hs
    choose α hα1 hα2 using fun i => hMem i s (by omega)
    set M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := windowMatrix w m with hMdef
    set Mi : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun i =>
      Matrix.of fun ℓ j => ⟪w⁻¹ ^ (j : ℕ) • A (y i (s - j)), y i (s + 1 - ℓ)⟫_ℝ with hMi
    set e0 : Fin (m + 1) → ℝ := fun j => if (j : ℕ) = 0 then 1 else 0 with he0
    set a : ℕ → Fin (m + 1) → ℝ := fun i j => α i j with ha
    have hM : Tendsto Mi atTop (𝓝 M) := by
      refine tendsto_pi_nhds.2 fun ℓ => tendsto_pi_nhds.2 fun j => ?_
      have hℓ := ℓ.2
      have hj := j.2
      have l : Tendsto (fun i => ⟪w⁻¹ ^ (j : ℕ) • A (y i (s - j)), y i (s + 1 - ℓ)⟫_ℝ) atTop
          (𝓝 ⟪w⁻¹ ^ (j : ℕ) • A (z (s - j)), z (s + 1 - ℓ)⟫_ℝ) :=
        ((hAlim _).const_smul _).inner (hlim _)
      have e : ⟪w⁻¹ ^ (j : ℕ) • A (z (s - j)), z (s + 1 - ℓ)⟫_ℝ = M ℓ j := by
        rw [real_inner_smul_left, real_inner_comm, hMdef, windowMatrix, Matrix.of_apply, mul_comm]
        congr 1
        rcases Nat.lt_or_ge (j : ℕ) (ℓ : ℕ) with hlt | hge
        · obtain ⟨d, hd'⟩ : ∃ d, (ℓ : ℕ) = j + d + 1 := ⟨ℓ - j - 1, by omega⟩
          obtain ⟨b, hb⟩ : ∃ b, s + 1 - (ℓ : ℕ) = b + 1 := ⟨s - ℓ, by omega⟩
          have e1 : s - (j : ℕ) = b + d + 1 := by omega
          rw [hb, e1, hsecond b d (by omega)]
          congr 1; omega
        · obtain ⟨d, hd'⟩ : ∃ d, (j : ℕ) = ℓ + d := ⟨j - ℓ, by omega⟩
          have e1 : s + 1 - (ℓ : ℕ) = s - j + d + 1 := by omega
          rw [e1, hfirst _ d (by omega)]
          congr 1; omega
      rw [← e]
      exact l
    have hb : Tendsto (fun i => (Mi i).mulVec (a i)) atTop (𝓝 (M.mulVec e0)) := by
      rw [tendsto_pi_nhds]
      intro ℓ
      have hℓ := ℓ.2
      have e1 : M.mulVec e0 ℓ = w ^ (ℓ : ℕ) := by
        rw [Matrix.mulVec, dotProduct, sum_eq_single (0 : Fin (m + 1))]
        · simp [he0, hMdef, windowMatrix]
        · intro j _ hj
          have h' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
          change M ℓ j * (if (j : ℕ) = 0 then (1 : ℝ) else 0) = 0
          rw [if_neg h', mul_zero]
        · intro h; exact absurd (mem_univ _) h
      have e2 : ∀ i, (Mi i).mulVec (a i) ℓ = ⟪y i (s + 1), y i (s + 1 - ℓ)⟫_ℝ := by
        intro i
        rw [Matrix.mulVec, dotProduct, hα2 i, sum_inner,
          ← Fin.sum_univ_eq_sum_range (fun j => ⟪(α i j * w⁻¹ ^ j) • A (y i (s - j)),
            y i (s + 1 - ℓ)⟫_ℝ)]
        refine sum_congr rfl fun j _ => ?_
        simp only [hMi, Matrix.of_apply, ha]
        rw [real_inner_smul_left, real_inner_smul_left]
        ring
      have e3 : ⟪z (s + 1), z (s + 1 - ℓ)⟫_ℝ = w ^ (ℓ : ℕ) := by
        obtain ⟨b, hb⟩ : ∃ b, s + 1 - (ℓ : ℕ) = b + 1 := ⟨s - ℓ, by omega⟩
        have e4 : s + 1 = b + (ℓ : ℕ) + 1 := by omega
        rw [hb, e4, hgram b ℓ (by omega)]
      rw [e1, ← e3]
      exact ((hlim (s + 1)).inner (hlim (s + 1 - ℓ))).congr fun i => (e2 i).symm
    have hαlim := tendsto_of_mulVec Mi M a e0 hM (windowMatrix_det_ne_zero hw0 hw1 m) hb
    have l1 : Tendsto (fun i => y i (s + 1)) atTop
        (𝓝 (∑ j : Fin (m + 1), (e0 j * w⁻¹ ^ (j : ℕ)) • A (z (s - j)))) := by
      have : ∀ i, y i (s + 1) = ∑ j : Fin (m + 1), (a i j * w⁻¹ ^ (j : ℕ)) • A (y i (s - j)) := by
        intro i
        rw [hα2 i, ← Fin.sum_univ_eq_sum_range (fun j => (α i j * w⁻¹ ^ j) • A (y i (s - j)))]
      simp only [this]
      refine tendsto_finsetSum _ fun j _ => ?_
      exact ((tendsto_pi_nhds.1 hαlim j).mul_const _).smul (hAlim _)
    have e4 : ∑ j : Fin (m + 1), (e0 j * w⁻¹ ^ (j : ℕ)) • A (z (s - j)) = A (z s) := by
      rw [sum_eq_single (0 : Fin (m + 1))]
      · simp [he0]
      · intro j _ hj
        have h' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
        change ((if (j : ℕ) = 0 then (1 : ℝ) else 0) * w⁻¹ ^ (j : ℕ)) • A (z (s - j)) = 0
        rw [if_neg h', zero_mul, zero_smul]
      · intro h; exact absurd (mem_univ _) h
    rw [e4] at l1
    exact tendsto_nhds_unique (hlim (s + 1)) l1
  refine ⟨fun t => z (m + 2 + t), fun t => hn _, fun t => ?_, fun t => ?_, fun j hj => ?_⟩
  · have := hstep (m + 2 + t) (by omega)
    simpa only [add_assoc] using this
  · have h2 := hd (m + 1 + t)
    rw [defect, sub_eq_zero] at h2
    have e1 : m + 2 + (t + 1) = m + 1 + t + 2 := by omega
    have e2 : m + 2 + t = m + 1 + t + 1 := by omega
    simp only
    rw [e1, e2, ← h2, ← hstep (m + 1 + t) (by omega), two_smul, add_sub_cancel_right]
  · have := hgram (m + 1) j hj
    have e1 : m + 2 + j = m + 1 + j + 1 := by omega
    simp only
    rw [e1, add_zero, this]

/-- If there is no ceiling orbit, the defects of a window of fixed length control the norm. -/
theorem exists_window_bound [ProperSpace V] {A : V →L[ℝ] V} (hA : Contr A) {w : ℝ} (hw0 : 0 < w)
    (hw1 : w < 1) (m : ℕ) (hno : ¬ ∃ x, IsCeilingOrbit A w m x) :
    ∃ (M : ℕ) (ε : ℝ), 0 < ε ∧ ∀ x, Relations A w m x → Member A w m x →
      ε * ‖x 1‖ ^ 2 ≤ ∑ s ∈ range M, ‖defect A x s‖ ^ 2 := by
  by_contra hcon
  push Not at hcon
  choose X hXR hXM hXlt using fun i : ℕ => hcon (i + 1) (1 / ((i : ℝ) + 1)) (by positivity)
  have hpos : ∀ i, 0 < ‖X i 1‖ := by
    intro i
    by_contra h
    have h0 : ‖X i 1‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    have := hXlt i
    rw [h0] at this
    have h1 : (0 : ℝ) ≤ ∑ s ∈ range (i + 1), ‖defect A (X i) s‖ ^ 2 :=
      sum_nonneg fun _ _ => by positivity
    norm_num at this
    linarith
  set Y : ℕ → ℕ → V := fun i s => (‖X i 1‖)⁻¹ • X i (1 + s) with hY
  have hYR : ∀ i, Relations A w m (Y i) := by
    intro i s j hj
    have h := (hXR i).shift 1 s j hj
    simp only at h
    simp only [hY]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, h, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  have hYM : ∀ i, Member A w m (Y i) := by
    intro i s hs
    obtain ⟨α, h1, h2⟩ := (hXM i).shift 1 s hs
    refine ⟨α, h1, ?_⟩
    simp only at h2
    simp only [hY]
    rw [h2, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_comm]
  have hY0 : ∀ i, ‖Y i 0‖ = 1 := by
    intro i
    simp only [hY, add_zero]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos i).ne']
  have hdef : ∀ i s, s ≤ i → ‖(‖X i 1‖)⁻¹ • defect A (X i) s‖ ^ 2 ≤ 1 / ((i : ℝ) + 1) := by
    intro i s hs
    have h1 : ‖defect A (X i) s‖ ^ 2 ≤ ∑ s ∈ range (i + 1), ‖defect A (X i) s‖ ^ 2 :=
      single_le_sum (f := fun s => ‖defect A (X i) s‖ ^ 2) (fun _ _ => by positivity)
        (mem_range.2 (by omega))
    have h2 := h1.trans (hXlt i).le
    have hX2 : 0 < ‖X i 1‖ ^ 2 := by have := hpos i; positivity
    rw [norm_smul, norm_inv, norm_norm, mul_pow, inv_pow]
    calc (‖X i 1‖ ^ 2)⁻¹ * ‖defect A (X i) s‖ ^ 2
        ≤ (‖X i 1‖ ^ 2)⁻¹ * (1 / ((i : ℝ) + 1) * ‖X i 1‖ ^ 2) := by gcongr
      _ = (‖X i 1‖ ^ 2)⁻¹ * ‖X i 1‖ ^ 2 * (1 / ((i : ℝ) + 1)) := by ring
      _ = 1 / ((i : ℝ) + 1) := by rw [inv_mul_cancel₀ hX2.ne', one_mul]
  have hYdef : ∀ i s, s + 1 ≤ i → ‖defect A (Y i) s‖ ^ 2 ≤ 1 / ((i : ℝ) + 1) := by
    intro i s hs
    have h1 : defect A (Y i) s = (‖X i 1‖)⁻¹ • defect A (X i) (s + 1) := by
      simp only [hY]
      rw [defect_smul]
      congr 1
      simp only [defect]
      have e1 : 1 + (s + 1) = s + 1 + 1 := by omega
      have e2 : 1 + s = s + 1 := by omega
      have e3 : 1 + (s + 2) = s + 1 + 2 := by omega
      rw [e1, e2, e3]
    rw [h1]
    exact hdef i (s + 1) hs
  have hbound : ∀ i s, ‖Y i s‖ ≤ ‖A‖ ^ s := by
    intro i s
    induction s with
    | zero => rw [hY0]; simp
    | succ s ih =>
      calc ‖Y i (s + 1)‖ ≤ ‖A‖ * ‖Y i s‖ := (hYR i).norm_succ_le s
        _ ≤ ‖A‖ * ‖A‖ ^ s := by gcongr
        _ = ‖A‖ ^ (s + 1) := by ring
  obtain ⟨z, φ, hφ, hlim⟩ := exists_subseq ‖A‖ Y hbound
  have hsmall : Tendsto (fun i => 1 / ((φ i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hφi : ∀ i, i ≤ φ i := hφ.id_le
  -- the limit has no defect
  have hd : ∀ t, defect A z t = 0 := by
    intro t
    have l1 : Tendsto (fun i => ‖defect A (Y (φ i)) t‖ ^ 2) atTop (𝓝 (‖defect A z t‖ ^ 2)) :=
      ((tendsto_defect A (fun i => Y (φ i)) z hlim t).norm).pow 2
    have l2 : Tendsto (fun i => ‖defect A (Y (φ i)) t‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hsmall
      filter_upwards [eventually_ge_atTop (t + 1)] with i hi
      exact hYdef (φ i) t (hi.trans (hφi i))
    have h := tendsto_nhds_unique l1 l2
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
  have h0 : ‖z 0‖ = 1 := by
    have l1 := (hlim 0).norm
    simp only [hY0] at l1
    exact tendsto_nhds_unique l1 tendsto_const_nhds |>.symm ▸ rfl
  have h1 : ‖z 1‖ = 1 := by
    have hstep : ∀ i, |1 - ‖Y i 1‖ ^ 2| ≤ ‖(‖X i 1‖)⁻¹ • defect A (X i) 0‖ := by
      intro i
      have g := inner_defect A (X i) 0 (X i 1)
      have r1 := hXR i 0 0 (Nat.zero_le m)
      have r2 := hXR i 1 0 (Nat.zero_le m)
      simp only [add_zero, zero_add, pow_zero, one_mul] at r1 r2
      rw [real_inner_self_eq_norm_sq, zero_add, r1, zero_add] at g
      have r2' : ⟪X i 2, A (X i 1)⟫_ℝ = ‖X i 2‖ ^ 2 := r2
      rw [r2'] at g
      have hX := hpos i
      have e1 : 1 - ‖Y i 1‖ ^ 2 = ⟪(‖X i 1‖)⁻¹ • defect A (X i) 0, Y i 0⟫_ℝ := by
        simp only [hY, add_zero]
        rw [real_inner_smul_left, real_inner_smul_right, g, norm_smul, norm_inv, norm_norm,
          mul_pow, inv_pow]
        have e2 : (1 : ℕ) + 1 = 2 := rfl
        rw [e2]
        field_simp
        ring
      rw [e1]
      calc |⟪(‖X i 1‖)⁻¹ • defect A (X i) 0, Y i 0⟫_ℝ|
          ≤ ‖(‖X i 1‖)⁻¹ • defect A (X i) 0‖ * ‖Y i 0‖ := abs_real_inner_le_norm _ _
        _ = ‖(‖X i 1‖)⁻¹ • defect A (X i) 0‖ := by rw [hY0, mul_one]
    have l1 : Tendsto (fun i => (1 - ‖Y (φ i) 1‖ ^ 2) ^ 2) atTop (𝓝 ((1 - ‖z 1‖ ^ 2) ^ 2)) :=
      (tendsto_const_nhds.sub (((hlim 1).norm).pow 2)).pow 2
    have l2 : Tendsto (fun i => (1 - ‖Y (φ i) 1‖ ^ 2) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => by positivity) (fun i => ?_) hsmall
      have g1 := hstep (φ i)
      have g2 := hdef (φ i) 0 (Nat.zero_le _)
      calc (1 - ‖Y (φ i) 1‖ ^ 2) ^ 2 = |1 - ‖Y (φ i) 1‖ ^ 2| ^ 2 := (sq_abs _).symm
        _ ≤ ‖(‖X (φ i) 1‖)⁻¹ • defect A (X (φ i)) 0‖ ^ 2 := by gcongr
        _ ≤ _ := g2
    have h := tendsto_nhds_unique l1 l2
    have h2 : 1 - ‖z 1‖ ^ 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 h
    have h3 : (‖z 1‖ - 1) * (‖z 1‖ + 1) = 0 := by linarith [h2, sq ‖z 1‖]
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · have := norm_nonneg (z 1); linarith
  exact hno (exists_orbit_of_limit hA hw0 hw1 (fun i => Y (φ i)) z hlim (fun i => hYR _)
    (fun i => hYM _) hd h0 h1)

/-- The energy of every tail is controlled by its first term. -/
theorem exists_tail_bound [ProperSpace V] {A : V →L[ℝ] V} (hA : Contr A) {w : ℝ} (hw0 : 0 < w)
    (hw1 : w < 1) (m : ℕ) (hno : ¬ ∃ x, IsCeilingOrbit A w m x) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ x, Relations A w m x → Member A w m x → ∀ k L,
      ∑ t ∈ range L, ‖x (k + t)‖ ^ 2 ≤ C * ‖x k‖ ^ 2 := by
  obtain ⟨M, ε, hε, hwin⟩ := exists_window_bound hA hw0 hw1 m hno
  have main : ∀ x, Relations A w m x → Member A w m x → ∀ L,
      ∑ t ∈ range L, ‖x t‖ ^ 2 ≤ (2 + 8 * M / ε) * ‖x 0‖ ^ 2 := by
    intro x hR hMem L
    have hR0 : ∀ t, ⟪x (t + 1), A (x t)⟫_ℝ = ‖x (t + 1)‖ ^ 2 := fun t => by
      simpa using hR t 0 (Nat.zero_le m)
    have h1 : ∀ p, ε * ‖x (p + 1)‖ ^ 2 ≤ ∑ s ∈ range M, ‖defect A x (p + s)‖ ^ 2 := by
      intro p
      have h := hwin _ (hR.shift p) (hMem.shift p)
      simpa only [defect, add_assoc] using h
    have h2 : ∑ p ∈ range L, ε * ‖x (p + 1)‖ ^ 2 ≤ ∑ s ∈ range M, 8 * ‖x 0‖ ^ 2 := by
      refine (sum_le_sum fun p _ => h1 p).trans ?_
      rw [sum_comm]
      refine sum_le_sum fun s _ => ?_
      refine le_trans ?_ (sum_defect_le hA x hR0 (s + L))
      rw [sum_range_add]
      have h3 : ∑ p ∈ range L, ‖defect A x (p + s)‖ ^ 2 = ∑ p ∈ range L, ‖defect A x (s + p)‖ ^ 2 :=
        sum_congr rfl fun p _ => by rw [add_comm]
      rw [h3]
      have h4 : (0 : ℝ) ≤ ∑ p ∈ range s, ‖defect A x p‖ ^ 2 := sum_nonneg fun _ _ => by positivity
      linarith
    rw [← mul_sum, sum_const, card_range, nsmul_eq_mul] at h2
    have h5 : ∑ p ∈ range L, ‖x (p + 1)‖ ^ 2 ≤ 8 * M / ε * ‖x 0‖ ^ 2 := by
      have e : 8 * M / ε * ‖x 0‖ ^ 2 = (M * (8 * ‖x 0‖ ^ 2)) / ε := by ring
      rw [e, le_div_iff₀ hε]
      linarith
    have h6 : ∑ t ∈ range L, ‖x t‖ ^ 2 ≤ ∑ t ∈ range (L + 1), ‖x t‖ ^ 2 := by
      rw [sum_range_succ]
      have : 0 ≤ ‖x L‖ ^ 2 := by positivity
      linarith
    rw [sum_range_succ'] at h6
    have h7 : 0 ≤ ‖x 0‖ ^ 2 := by positivity
    nlinarith
  refine ⟨2 + 8 * M / ε, by have : (0 : ℝ) ≤ 8 * M / ε := by positivity
                            linarith, fun x hR hMem k L => ?_⟩
  have := main _ (hR.shift k) (hMem.shift k) L
  simpa using this

end AndersonCeiling
