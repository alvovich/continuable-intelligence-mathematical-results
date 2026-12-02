import CoupledAffineRecovery.Model

open scoped BigOperators

namespace CoupledAffineRecovery

def CubeBound {n : ℕ} (D : Cube n → Target n) (r : ℝ) : Prop :=
  ∀ z, B z → l1 (walsh n z - D (quotient n z)) ≤ r

def SampleBound {n : ℕ} (D : Report n → Paired n) (r : ℝ) : Prop :=
  ∀ f, Model f → l1 (predict f - D (observe f)) ≤ r

noncomputable def push {n : ℕ} (D : Cube (n + 1) → Target (n + 1)) : Report n → Paired n :=
  fun y ↦ pair n (D (sampleRead n y))

noncomputable def pull {n : ℕ} (D : Report n → Paired n) : Cube (n + 1) → Target (n + 1) :=
  fun y ↦ diff n (D (sampleMap n y))

theorem push_bound {n : ℕ} {D : Cube (n + 1) → Target (n + 1)} {r : ℝ} :
    CubeBound D r ↔ SampleBound (push D) r := by
  have he (z : Cube (n + 1)) :
      l1 (predict (lift z) - push D (observe (lift z))) =
        l1 (walsh (n + 1) z - D (quotient (n + 1) z)) := by
    rw [predict_lift, observe_lift, push, sampleRead_sampleMap, ← map_sub, pair_l1]
  constructor
  · intro h f hf
    obtain ⟨z, hz, rfl⟩ := (model_iff f).mp hf
    rw [he]
    exact h z hz
  · intro h z hz
    rw [← he]
    exact h (lift z) ((model_iff _).mpr ⟨z, hz, rfl⟩)

theorem pull_bound {n : ℕ} {D : Report n → Paired n} {r : ℝ}
    (h : SampleBound D r) : CubeBound (pull D) r := by
  intro z hz
  have hb := h (lift z) ((model_iff _).mpr ⟨z, hz, rfl⟩)
  rw [← diff_pair (walsh (n + 1) z), pull, ← map_sub]
  have hd := diff_l1 (predict (lift z) - D (observe (lift z)))
  rw [predict_lift, observe_lift] at hd
  exact hd.trans hb

theorem push_affine {n : ℕ} (A : Cube (n + 1) →ₗ[ℝ] Target (n + 1)) (b : Target (n + 1)) :
    push (fun y ↦ A y + b) =
      fun y ↦ ((pair n).comp (A.comp (sampleRead n))) y + pair n b := by
  funext y
  exact map_add (pair n) _ _

theorem pull_affine {n : ℕ} (A : Report n →ₗ[ℝ] Paired n) (b : Paired n) :
    pull (fun y ↦ A y + b) =
      fun y ↦ ((diff n).comp (A.comp (sampleMap n))) y + diff n b := by
  funext y
  exact map_add (diff n) _ _

theorem same_unrestricted_bounds {n : ℕ} (r : ℝ) :
    (∃ D : Report n → Paired n, SampleBound D r) ↔
      ∃ D : Cube (n + 1) → Target (n + 1), CubeBound D r :=
  ⟨fun ⟨D, h⟩ ↦ ⟨pull D, pull_bound h⟩, fun ⟨D, h⟩ ↦ ⟨push D, push_bound.mp h⟩⟩

theorem same_affine_bounds {n : ℕ} (r : ℝ) :
    (∃ (A : Report n →ₗ[ℝ] Paired n) (b : Paired n), SampleBound (fun y ↦ A y + b) r) ↔
      ∃ (A : Cube (n + 1) →ₗ[ℝ] Target (n + 1)) (b : Target (n + 1)),
        CubeBound (fun y ↦ A y + b) r := by
  constructor
  · rintro ⟨A, b, h⟩
    exact ⟨_, _, by simpa only [pull_affine] using pull_bound h⟩
  · rintro ⟨A, b, h⟩
    exact ⟨_, _, by simpa only [push_affine] using push_bound.mp h⟩

theorem l1_sub_le {ι : Type*} [Fintype ι] (x y z : ι → ℝ) :
    l1 (x - z) ≤ l1 (x - y) + l1 (y - z) := by
  rw [l1, l1, l1, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ ↦ abs_sub_le (x i) (y i) (z i))

theorem fiber_bound {n : ℕ} {z w : Cube n} (hz : B z) (hw : B w)
    (he : quotient n z = quotient n w) : l1 (walsh n z - walsh n w) ≤ 2 := by
  let x := walsh n z - walsh n w
  let s : Sign n := fun i ↦ phase (x i)
  have hs := congrFun (sub_eq_embed_of_equal he) s
  have hb : l1 x = z s - w s := by
    change z s - w s = dot s x at hs
    rw [dot_phase x] at hs
    exact hs.symm
  rw [hb]
  have hz' := (abs_le.mp (hz s)).2
  have hw' := (abs_le.mp (hw s)).1
  linarith

theorem exists_cubeBound_two (n : ℕ) : ∃ D : Cube n → Target n, CubeBound D 2 := by
  classical
  let D (y : Cube n) : Target n :=
    if h : ∃ z, B z ∧ quotient n z = y then walsh n (Classical.choose h) else 0
  refine ⟨D, fun z hz ↦ ?_⟩
  have he : ∃ w, B w ∧ quotient n w = quotient n z := ⟨z, hz, rfl⟩
  dsimp only [D]
  rw [dif_pos he]
  exact fiber_bound hz (Classical.choose_spec he).1 (Classical.choose_spec he).2.symm

theorem cubeBound_one {n : ℕ} {D : Cube (n + 1) → Target (n + 1)} {r : ℝ}
    (h : CubeBound D r) : 1 ≤ r := by
  classical
  let x : Target (n + 1) := Pi.single 0 1
  have hxl : l1 x = 1 := by
    have he (i : Fin (n + 1)) : |x i| = if i = 0 then 1 else 0 := by
      by_cases hi : i = 0 <;> simp [x, hi]
    simp [l1, he]
  have hnl : l1 (-x) = 1 := by simpa only [l1, Pi.neg_apply, abs_neg] using hxl
  have h1 := h (embed (n + 1) x) (fun s ↦ (dot_le_l1 s x).trans_eq hxl)
  have h2 := h (embed (n + 1) (-x)) (fun s ↦ (dot_le_l1 s (-x)).trans_eq hnl)
  simp only [quotient_embed, walsh_embed] at h1 h2
  have he : l1 (D 0 - (-x)) = l1 ((-x) - D 0) := by
    unfold l1
    exact Finset.sum_congr rfl (fun i _ ↦ abs_sub_comm _ _)
  have hs := l1_sub_le x (D 0) (-x)
  rw [he] at hs
  have hleft : l1 (x - (-x)) = 2 := by
    have hp (i : Fin (n + 1)) : |(x - (-x)) i| = 2 * |x i| := by
      change |x i - -x i| = 2 * |x i|
      rw [show x i - -x i = 2 * x i by ring, abs_mul,
        abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    simp only [l1, hp, ← Finset.mul_sum]
    change 2 * l1 x = 2
    rw [hxl, mul_one]
  rw [hleft] at hs
  linarith

noncomputable def affineBounds (n : ℕ) : Set ℝ :=
  {r | ∃ (A : Report n →ₗ[ℝ] Paired n) (b : Paired n), SampleBound (fun y ↦ A y + b) r}

noncomputable def unrestrictedBounds (n : ℕ) : Set ℝ :=
  {r | ∃ D : Report n → Paired n, SampleBound D r}

theorem affine_exact (n : ℕ) : IsLeast (affineBounds n) (constantValue (n + 1)) := by
  constructor
  · exact (same_affine_bounds _).mpr ⟨0, 0, affine_residual_attains⟩
  · intro r hr
    obtain ⟨A, b, h⟩ := (same_affine_bounds r).mp hr
    exact affine_residual_lower A b h

theorem unrestricted_lower (n : ℕ) {r : ℝ} (h : r ∈ unrestrictedBounds n) : 1 ≤ r := by
  obtain ⟨D, hD⟩ := (same_unrestricted_bounds r).mp h
  exact cubeBound_one hD

theorem unrestricted_upper (n : ℕ) : 2 ∈ unrestrictedBounds n :=
  (same_unrestricted_bounds 2).mpr (exists_cubeBound_two (n + 1))

theorem component_card (n : ℕ) : Fintype.card (Component n) = 2 * (n + 1) := by simp

theorem risk_ratio_lower (n : ℕ) :
    Real.sqrt ((Fintype.card (Component n) : ℝ) / 24) ≤
      sInf (affineBounds n) / sInf (unrestrictedBounds n) := by
  have he := (affine_exact n).csInf_eq
  rw [he]
  have hb : BddBelow (unrestrictedBounds n) := ⟨1, fun _ h ↦ unrestricted_lower n h⟩
  have hn : (unrestrictedBounds n).Nonempty := ⟨2, unrestricted_upper n⟩
  have hr₁ : 1 ≤ sInf (unrestrictedBounds n) := le_csInf hn (fun _ h ↦ unrestricted_lower n h)
  have hr₂ : sInf (unrestrictedBounds n) ≤ 2 := csInf_le hb (unrestricted_upper n)
  have hr : 0 < sInf (unrestrictedBounds n) := zero_lt_one.trans_le hr₁
  have hconst := constantValue_lower (Nat.succ_pos n)
  rw [component_card, Nat.cast_mul, Nat.cast_ofNat]
  have hc : 0 ≤ (↑(n + 1) : ℝ) / 3 := by positivity
  calc
    _ = Real.sqrt ((↑(n + 1) : ℝ) / 3) / 2 := by
      rw [← show Real.sqrt (4 : ℝ) = 2 by norm_num, ← Real.sqrt_div hc]
      congr 1
      ring
    _ ≤ constantValue (n + 1) / 2 := div_le_div_of_nonneg_right hconst (by norm_num)
    _ ≤ _ := div_le_div_of_nonneg_left (mean_abs_nonneg total) hr hr₂

end CoupledAffineRecovery
