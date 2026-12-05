import AndersonCeiling.Energy

/-!
# Sequences without defect

A sequence that satisfies the orthogonality relations of `AA(m)` exactly and has no adjoint defect
has constant norm and the Gram band `⟨z_{b+d}, z_b⟩ = w ^ d`, `d ≤ m`.
-/

set_option autoImplicit false

namespace AndersonCeiling

open Finset
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The orthogonality relations of the rescaled mixed points of `AA(m)`. -/
def Relations (A : V →L[ℝ] V) (w : ℝ) (m : ℕ) (x : ℕ → V) : Prop :=
  ∀ s j, j ≤ m → ⟪x (s + j + 1), A (x s)⟫_ℝ = w ^ j * ‖x (s + j + 1)‖ ^ 2

/-- Each rescaled mixed point lies in the affine hull of its window. -/
def Member (A : V →L[ℝ] V) (w : ℝ) (m : ℕ) (x : ℕ → V) : Prop :=
  ∀ s, m ≤ s → ∃ α : ℕ → ℝ, ∑ j ∈ range (m + 1), α j = 1 ∧
    x (s + 1) = ∑ j ∈ range (m + 1), (α j * w⁻¹ ^ j) • A (x (s - j))

theorem Relations.shift {A : V →L[ℝ] V} {w : ℝ} {m : ℕ} {x : ℕ → V} (h : Relations A w m x)
    (p : ℕ) : Relations A w m fun s => x (p + s) := by
  intro s j hj
  have := h (p + s) j hj
  simpa only [add_assoc] using this

theorem Member.shift {A : V →L[ℝ] V} {w : ℝ} {m : ℕ} {x : ℕ → V} (h : Member A w m x)
    (p : ℕ) : Member A w m fun s => x (p + s) := by
  intro s hs
  obtain ⟨α, h1, h2⟩ := h (p + s) (by omega)
  refine ⟨α, h1, ?_⟩
  simp only
  rw [← add_assoc, h2]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [Nat.add_sub_assoc (by omega)]

theorem Relations.norm_succ_le {A : V →L[ℝ] V} {w : ℝ} {m : ℕ} {x : ℕ → V}
    (h : Relations A w m x) (s : ℕ) : ‖x (s + 1)‖ ≤ ‖A‖ * ‖x s‖ := by
  have h0 := h s 0 (Nat.zero_le m)
  simp only [add_zero, pow_zero, one_mul] at h0
  rcases eq_or_ne (x (s + 1)) 0 with hz | hz
  · rw [hz, norm_zero]; positivity
  · have hpos : 0 < ‖x (s + 1)‖ := norm_pos_iff.2 hz
    have h1 : ‖x (s + 1)‖ * ‖x (s + 1)‖ ≤ ‖x (s + 1)‖ * (‖A‖ * ‖x s‖) := by
      calc ‖x (s + 1)‖ * ‖x (s + 1)‖ = ⟪x (s + 1), A (x s)⟫_ℝ := by rw [h0, sq]
        _ ≤ ‖x (s + 1)‖ * ‖A (x s)‖ := real_inner_le_norm _ _
        _ ≤ ‖x (s + 1)‖ * (‖A‖ * ‖x s‖) := by gcongr; exact A.le_opNorm _
    exact le_of_mul_le_mul_left h1 hpos

/-- Long windows force the two diagonal averages to agree: this is the imaginary part of the
numerical range. -/
theorem average_eq {A : V →L[ℝ] V} (hA : Contr A) (Z : ℕ → V) (hn : ∀ t, ‖Z t‖ = 1)
    (h0 : ∀ t, ⟪Z (t + 1), A (Z t)⟫_ℝ = 1) (d : ℕ) (c e : ℝ)
    (hc : ∀ b, ⟪Z (d + 1 + b + 1), A (Z b)⟫_ℝ = c) (he : ∀ b, ⟪Z b, A (Z (d + b))⟫_ℝ = e) :
    c = e := by
  have key : ∀ N : ℕ, ((N : ℝ) * c - (N + 1) * e) ^ 2 ≤ 4 * d + 8 * N + 8 := by
    intro N
    set u : ℕ → V := fun t => if t < d + N + 2 then Z t else 0 with hu
    set v : ℕ → V := fun t => if d + 1 ≤ t ∧ t < d + N + 2 then Z (t - (d + 1)) else 0 with hv
    have hu1 : ∀ t, t < d + N + 2 → u t = Z t := fun t ht => by simp only [hu]; rw [if_pos ht]
    have hu0 : ∀ t, d + N + 2 ≤ t → u t = 0 := fun t ht => by
      simp only [hu]; rw [if_neg (by omega)]
    have hv0 : ∀ t, d + N + 2 ≤ t → v t = 0 := fun t ht => by
      simp only [hv]; rw [if_neg (by omega)]
    have hv0' : ∀ t, t < d + 1 → v t = 0 := fun t ht => by
      simp only [hv]; rw [if_neg (by omega)]
    have hv1 : ∀ b, b ≤ N → v (d + 1 + b) = Z b := fun b hb => by
      simp only [hv]; rw [if_pos (by omega), Nat.add_sub_cancel_left]
    have h := hA (d + N + 2) u v hu0 hv0
    have s1 : ∑ t ∈ range (d + N + 2), ⟪u (t + 1), A (u t)⟫_ℝ = d + N + 1 := by
      rw [sum_range_succ, hu0 (d + N + 1 + 1) le_rfl, inner_zero_left, add_zero]
      rw [sum_congr rfl (g := fun _ => (1 : ℝ))]
      · simp
      · intro t ht
        have := mem_range.1 ht
        rw [hu1 _ (by omega), hu1 _ (by omega), h0]
    have s2 : ∑ t ∈ range (d + N + 2), ⟪v (t + 1), A (v t)⟫_ℝ = N := by
      have hK : d + N + 2 = d + 1 + (N + 1) := by omega
      rw [hK, sum_range_add, sum_eq_zero, zero_add, sum_range_succ,
        hv0 (d + 1 + N + 1) (by omega), inner_zero_left, add_zero]
      · rw [sum_congr rfl (g := fun _ => (1 : ℝ))]
        · simp
        · intro b hb
          have := mem_range.1 hb
          rw [add_assoc (d + 1) b 1, hv1 _ (by omega), hv1 _ (by omega), h0]
      · intro t ht
        rw [hv0' t (mem_range.1 ht), map_zero, inner_zero_right]
    have s3 : ∑ t ∈ range (d + N + 2), ⟪u (t + 1), A (v t)⟫_ℝ = N * c := by
      have hK : d + N + 2 = d + 1 + (N + 1) := by omega
      rw [hK, sum_range_add, sum_eq_zero, zero_add, sum_range_succ,
        hu0 (d + 1 + N + 1) (by omega), inner_zero_left, add_zero]
      · rw [sum_congr rfl (g := fun _ => c)]
        · simp
        · intro b hb
          have := mem_range.1 hb
          rw [hv1 _ (by omega), hu1 _ (by omega), hc]
      · intro t ht
        rw [hv0' t (mem_range.1 ht), map_zero, inner_zero_right]
    have s4 : ∑ t ∈ range (d + N + 2), ⟪v (t + 1), A (u t)⟫_ℝ = (N + 1) * e := by
      have hK : d + N + 2 = d + (N + 1 + 1) := by omega
      rw [hK, sum_range_add, sum_eq_zero, zero_add, sum_range_succ,
        hv0 (d + (N + 1) + 1) (by omega), inner_zero_left, add_zero]
      · rw [sum_congr rfl (g := fun _ => e)]
        · simp
        · intro b hb
          have := mem_range.1 hb
          have e1 : d + b + 1 = d + 1 + b := by omega
          rw [e1, hv1 _ (by omega), hu1 _ (by omega), he]
      · intro t ht
        have := mem_range.1 ht
        rw [hv0' (t + 1) (by omega), inner_zero_left]
    have s5 : ∑ t ∈ range (d + N + 2), ‖u t‖ ^ 2 = d + N + 2 := by
      rw [sum_congr rfl (g := fun _ => (1 : ℝ))]
      · simp
      · intro t ht
        rw [hu1 _ (mem_range.1 ht), hn, one_pow]
    have s6 : ∑ t ∈ range (d + N + 2), ‖v t‖ ^ 2 = N + 1 := by
      have hK : d + N + 2 = d + 1 + (N + 1) := by omega
      rw [hK, sum_range_add, sum_eq_zero, zero_add]
      · rw [sum_congr rfl (g := fun _ => (1 : ℝ))]
        · simp
        · intro b hb
          rw [hv1 _ (by have := mem_range.1 hb; omega), hn, one_pow]
      · intro t ht
        rw [hv0' t (mem_range.1 ht)]; simp
    rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, s1, s2, s3, s4, s5, s6] at h
    nlinarith [h]
  -- the growth in `N`
  by_contra hne
  set δ := c - e with hδ
  have hδ0 : δ ≠ 0 := sub_ne_zero.2 hne
  have hδ2 : 0 < δ ^ 2 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * |δ * e| + 4 * d + 16) / δ ^ 2)
  have hN' : 2 * |δ * e| + 4 * d + 16 < N * δ ^ 2 := by
    rwa [div_lt_iff₀ hδ2] at hN
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hNpos : (1 : ℝ) ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hN'
      have := abs_nonneg (δ * e)
      simp only [Nat.cast_zero, zero_mul] at hN'
      linarith
    · exact_mod_cast h
  have h1 := key N
  have h2 : ((N : ℝ) * c - (N + 1) * e) = N * δ - e := by rw [hδ]; ring
  rw [h2] at h1
  have h3 : δ * e ≤ |δ * e| := le_abs_self _
  have h4 : (N : ℝ) * (N * δ ^ 2) ≤ N * (2 * |δ * e| + 4 * d + 16) := by
    nlinarith [sq_nonneg e, mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 2 * N),
      mul_le_mul_of_nonneg_right hNpos hd]
  have h5 := le_of_mul_le_mul_left h4 (by linarith)
  linarith

variable [CompleteSpace V]

section NoDefect

variable {A : V →L[ℝ] V} {w : ℝ} {m : ℕ} {z : ℕ → V}

theorem inner_of_noDefect (hd : ∀ t, defect A z t = 0) (t : ℕ) (v : V) :
    ⟪z (t + 2), A v⟫_ℝ = 2 * ⟪z (t + 1), v⟫_ℝ - ⟪v, A (z t)⟫_ℝ := by
  have h := inner_defect A z t v
  rw [hd, inner_zero_left] at h
  linarith

theorem norm_of_noDefect (hR : Relations A w m z) (hd : ∀ t, defect A z t = 0)
    (h0 : ‖z 0‖ = 1) (h1 : ‖z 1‖ = 1) (t : ℕ) : ‖z t‖ = 1 := by
  have hR0 : ∀ s, ⟪z (s + 1), A (z s)⟫_ℝ = ‖z (s + 1)‖ ^ 2 := fun s => by
    simpa using hR s 0 (Nat.zero_le m)
  have key : ∀ t, ‖z (t + 1)‖ = 1 := by
    intro t
    induction t with
    | zero => exact h1
    | succ t ih =>
      have h := inner_of_noDefect hd t (z (t + 1))
      rw [hR0 (t + 1), hR0 t, real_inner_self_eq_norm_sq, ih] at h
      have h2 : ‖z (t + 1 + 1)‖ ^ 2 = 1 := by
        have : ‖z (t + 1 + 1)‖ ^ 2 = 2 * 1 ^ 2 - 1 ^ 2 := h
        linarith
      have h3 : (‖z (t + 1 + 1)‖ - 1) * (‖z (t + 1 + 1)‖ + 1) = 0 := by
        linarith [h2, sq (‖z (t + 1 + 1)‖)]
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · have := norm_nonneg (z (t + 1 + 1)); linarith
  cases t with
  | zero => exact h0
  | succ t => exact key t

/-- The shifted Gram entries do not depend on the position. -/
theorem gram_step (hR : Relations A w m z) (hd : ∀ t, defect A z t = 0) (hn : ∀ t, ‖z t‖ = 1)
    (d : ℕ) (hdm : d + 1 ≤ m) (b : ℕ) :
    ⟪z (b + d + 3), z (b + 2)⟫_ℝ = ⟪z (b + d + 2), z (b + 1)⟫_ℝ := by
  have r1 : ⟪z (b + 2 + (d + 1) + 1), A (z (b + 2))⟫_ℝ = w ^ (d + 1) := by
    rw [hR _ _ hdm, hn]; ring
  have r2 : ⟪z (b + (d + 1) + 1), A (z b)⟫_ℝ = w ^ (d + 1) := by
    rw [hR _ _ hdm, hn]; ring
  have f1 := inner_of_noDefect hd (b + d + 2) (z (b + 2))
  have f2 := inner_of_noDefect hd b (z (b + d + 2))
  have e1 : b + 2 + (d + 1) + 1 = b + d + 2 + 2 := by omega
  have e2 : b + (d + 1) + 1 = b + d + 2 := by omega
  rw [e1] at r1
  rw [e2] at r2
  rw [r1] at f1
  rw [r2, real_inner_comm] at f2
  have f1' : w ^ (d + 1) = 2 * ⟪z (b + d + 3), z (b + 2)⟫_ℝ - ⟪z (b + 2), A (z (b + d + 2))⟫_ℝ := f1
  rw [real_inner_comm] at f2
  rw [real_inner_comm (z (b + 1)) (z (b + d + 2))]
  linarith

/-- The Gram band and the second diagonal band of a defect-free sequence. -/
theorem gram_band (hA : Contr A) (hR : Relations A w m z) (hd : ∀ t, defect A z t = 0)
    (h0 : ‖z 0‖ = 1) (h1 : ‖z 1‖ = 1) :
    (∀ t, ‖z t‖ = 1) ∧ ∀ d, d + 1 ≤ m → ∀ b,
      ⟪z (b + d + 2), z (b + 1)⟫_ℝ = w ^ (d + 1) ∧
      ⟪z (b + 1), A (z (b + d + 1))⟫_ℝ = w ^ (d + 1) := by
  have hn := norm_of_noDefect hR hd h0 h1
  refine ⟨hn, fun d hdm b => ?_⟩
  have hconst : ∀ b, ⟪z (b + d + 2), z (b + 1)⟫_ℝ = ⟪z (0 + d + 2), z (0 + 1)⟫_ℝ := by
    intro b
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [← ih, ← gram_step hR hd hn d hdm b]
      have e1 : b + 1 + d + 2 = b + d + 3 := by omega
      rw [e1]
  set γ := ⟪z (0 + d + 2), z (0 + 1)⟫_ℝ with hγ
  have hsecond : ∀ b, ⟪z (b + 1), A (z (b + d + 1))⟫_ℝ = 2 * γ - w ^ (d + 1) := by
    intro b
    have f := inner_of_noDefect hd (b + d + 1) (z (b + 1))
    have r : ⟪z (b + 1 + (d + 1) + 1), A (z (b + 1))⟫_ℝ = w ^ (d + 1) := by
      rw [hR _ _ hdm, hn]; ring
    have e1 : b + 1 + (d + 1) + 1 = b + d + 1 + 2 := by omega
    rw [e1] at r
    rw [r] at f
    have hb : ⟪z (b + d + 1 + 1), z (b + 1)⟫_ℝ = γ := hconst b
    rw [hb] at f
    linarith
  have havg : w ^ (d + 1) = 2 * γ - w ^ (d + 1) := by
    refine average_eq hA (fun t => z (t + 1)) (fun t => hn _) (fun t => ?_) d _ _
      (fun b => ?_) (fun b => ?_)
    · have := hR (t + 1) 0 (Nat.zero_le m)
      rw [hn] at this
      simpa using this
    · have := hR (b + 1) (d + 1) hdm
      rw [hn] at this
      have e1 : d + 1 + b + 1 + 1 = b + 1 + (d + 1) + 1 := by omega
      rw [e1, this]; ring
    · have := hsecond b
      have e1 : d + b + 1 = b + d + 1 := by omega
      rw [e1, this]
  constructor
  · rw [hconst b]; linarith
  · rw [hsecond b]; linarith

end NoDefect

end AndersonCeiling
