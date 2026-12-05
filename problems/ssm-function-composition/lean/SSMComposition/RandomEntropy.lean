import Mathlib

set_option autoImplicit false

/-!
# Entropy on uniform laws of finite sets of functions

`𝔼 f ∈ F` is the average over a finite set. For a set `F` of functions `[N] → [N]`: the defect of
`F`, the divergence of the value at a point from the uniform law, subadditivity of the entropy, the
Donsker-Varadhan inequality and the splitting inequality.
-/

namespace SSMComposition.Entropy

open Finset
open scoped BigOperators

/-- `ln (N ^ N / |F|)`. -/
noncomputable def defect {N : ℕ} (F : Finset (Fin N → Fin N)) : ℝ :=
  N * Real.log N - Real.log #F

/-- The number of elements of `F` with the value `y` at `x`. -/
def count {N : ℕ} (F : Finset (Fin N → Fin N)) (x y : Fin N) : ℕ := #{f ∈ F | f x = y}

/-- The divergence of the law of `f x`, `f` uniform on `F`, from the uniform law on `[N]`. -/
noncomputable def divergence {N : ℕ} (F : Finset (Fin N → Fin N)) (x : Fin N) : ℝ :=
  𝔼 f ∈ F, Real.log (N * count F x (f x) / #F)

theorem count_pos {N : ℕ} {F : Finset (Fin N → Fin N)} {f : Fin N → Fin N} (hf : f ∈ F)
    (x : Fin N) : 0 < count F x (f x) :=
  card_pos.mpr ⟨f, by simp [hf]⟩

/-- An average of logarithms. -/
theorem expect_log_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (t : ι → ℝ)
    (ht : ∀ i ∈ s, 0 < t i) (h : 𝔼 i ∈ s, t i ≤ 1) : 𝔼 i ∈ s, Real.log (t i) ≤ 0 := by
  have h1 : 𝔼 i ∈ s, Real.log (t i) ≤ 𝔼 i ∈ s, (t i - 1) :=
    expect_le_expect fun i hi => Real.log_le_sub_one_of_pos (ht i hi)
  rw [expect_sub_distrib, expect_const hs] at h1
  linarith

/-- The average of the inverse probabilities, weighted. -/
theorem expect_fiber_weight {ι κ : Type*} [DecidableEq κ] {s : Finset ι} (hs : s.Nonempty)
    (g : ι → κ) (ψ : κ → ℝ) :
    𝔼 i ∈ s, ψ (g i) * (#s / #{j ∈ s | g j = g i}) = ∑ b ∈ s.image g, ψ b := by
  have hs' : (#s : ℝ) ≠ 0 := by simp [hs.ne_empty]
  rw [expect_eq_sum_div_card, sum_comp (fun b => ψ b * (#s / #{j ∈ s | g j = b})) g, sum_div]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
  have : (#{j ∈ s | g j = g i} : ℝ) ≠ 0 := by
    have : 0 < #{j ∈ s | g j = g i} := card_pos.mpr ⟨i, by simp [hi]⟩
    positivity
  rw [nsmul_eq_mul]
  field_simp

/-- Splitting: the average of `ln (|F| / |class of f|)` is at most the logarithm of the number of
classes. -/
theorem expect_log_split {ι κ : Type*} [DecidableEq κ] {s : Finset ι} (hs : s.Nonempty)
    (g : ι → κ) :
    𝔼 i ∈ s, (Real.log #s - Real.log #{j ∈ s | g j = g i}) ≤ Real.log #(s.image g) := by
  have hs' : (0 : ℝ) < #s := by exact_mod_cast card_pos.mpr hs
  have hv : (0 : ℝ) < #(s.image g) := by exact_mod_cast card_pos.mpr (hs.image g)
  have hc : ∀ i ∈ s, (0 : ℝ) < #{j ∈ s | g j = g i} := fun i hi => by
    exact_mod_cast card_pos.mpr ⟨i, by simp [hi]⟩
  have h := expect_log_le hs (fun i => (#(s.image g) : ℝ)⁻¹ * (#s / #{j ∈ s | g j = g i}))
    (fun i hi => by have := hc i hi; positivity) (by
      rw [expect_fiber_weight hs g fun _ => (#(s.image g) : ℝ)⁻¹]
      simp [hv.ne'])
  rw [expect_congr rfl fun i hi => show Real.log ((#(s.image g) : ℝ)⁻¹ *
      (#s / #{j ∈ s | g j = g i})) = (Real.log #s - Real.log #{j ∈ s | g j = g i}) -
        Real.log #(s.image g) by
      have := hc i hi
      rw [Real.log_mul (by positivity) (by positivity), Real.log_inv,
        Real.log_div (by positivity) (by positivity)]
      ring, expect_sub_distrib, expect_const hs] at h
  linarith

theorem expect_defect {N : ℕ} {κ : Type*} [DecidableEq κ] {F : Finset (Fin N → Fin N)}
    (hF : F.Nonempty) (g : (Fin N → Fin N) → κ) {c : ℝ} (hc : Real.log #(F.image g) ≤ c) :
    𝔼 f ∈ F, defect {h ∈ F | g h = g f} ≤ defect F + c := by
  have h := expect_log_split hF g
  have : 𝔼 f ∈ F, defect {h ∈ F | g h = g f} =
      𝔼 f ∈ F, (defect F + (Real.log #F - Real.log #{h ∈ F | g h = g f})) :=
    expect_congr rfl fun f _ => by simp only [defect]; ring
  rw [this, expect_add_distrib, expect_const hF]
  linarith

/-- Subadditivity of the entropy. -/
theorem sum_divergence_le {N : ℕ} {F : Finset (Fin N → Fin N)} (hF : F.Nonempty) :
    ∑ x, divergence F x ≤ defect F := by
  have hF' : (0 : ℝ) < #F := by exact_mod_cast card_pos.mpr hF
  have hN : ∀ f ∈ F, ∀ x : Fin N, (0 : ℝ) < N * count F x (f x) / #F := fun f hf x => by
    have h1 := count_pos hf x
    have h2 : 0 < N := x.pos
    positivity
  have hq : ∀ f ∈ F, (0 : ℝ) < #F * ∏ x, ((count F x (f x) : ℝ) / #F) := fun f hf =>
    mul_pos hF' (prod_pos fun x _ => by have := count_pos hf x; positivity)
  have htot : ∑ f : Fin N → Fin N, ∏ x, ((count F x (f x) : ℝ) / #F) = 1 := by
    have := (Finset.prod_univ_sum (fun _ : Fin N => (univ : Finset (Fin N)))
      fun x y => (count F x y : ℝ) / #F).symm
    rw [Fintype.piFinset_univ] at this
    rw [this]
    refine prod_eq_one fun x _ => ?_
    rw [← sum_div, div_eq_one_iff_eq hF'.ne', ← Nat.cast_sum]
    congr 1
    exact (card_eq_sum_card_fiberwise fun f _ => by simp).symm
  have h := expect_log_le hF (fun f => (#F : ℝ) * ∏ x, ((count F x (f x) : ℝ) / #F)) hq (by
    rw [← mul_expect, expect_eq_sum_div_card, mul_div_cancel₀ _ hF'.ne', ← htot]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun f _ _ =>
      prod_nonneg fun x _ => by positivity)
  have e : ∀ f ∈ F, Real.log ((#F : ℝ) * ∏ x, ((count F x (f x) : ℝ) / #F)) =
      ∑ x, Real.log (N * count F x (f x) / #F) - defect F := fun f hf => by
    have : ∀ x : Fin N, Real.log (N * count F x (f x) / #F) =
        Real.log N + Real.log ((count F x (f x) : ℝ) / #F) := fun x => by
      have h1 := count_pos hf x
      have h2 : 0 < N := x.pos
      rw [mul_div_assoc, Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul hF'.ne' (prod_pos fun x _ => by
      have := count_pos hf x; positivity).ne', Real.log_prod fun x _ => by
      have := count_pos hf x; positivity]
    simp only [this, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, defect]
    ring
  rw [expect_congr rfl e, expect_sub_distrib, expect_const hF, expect_sum_comm] at h
  simpa only [divergence] using sub_nonpos.mp h

/-- The variational inequality for a test function with values in `[0, 1]`. -/
theorem expect_le {N : ℕ} {F : Finset (Fin N → Fin N)} (hF : F.Nonempty) (x : Fin N)
    (φ : Fin N → ℝ) (h0 : ∀ y, 0 ≤ φ y) (h1 : ∀ y, φ y ≤ 1) :
    𝔼 f ∈ F, φ (f x) ≤ min (divergence F x) 1 + (Real.exp 1 - 1) / N * ∑ y, φ y := by
  have hN : 0 < N := x.pos
  have hF' : (0 : ℝ) < #F := by exact_mod_cast card_pos.mpr hF
  have he : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hs : 0 ≤ ∑ y, φ y := sum_nonneg fun y _ => h0 y
  set κ := (Real.exp 1 - 1) / N * ∑ y, φ y with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hone : 𝔼 f ∈ F, φ (f x) ≤ 1 := by
    have := expect_le_expect (s := F) (f := fun f => φ (f x)) (g := fun _ => (1 : ℝ))
      fun f _ => h1 _
    rwa [expect_const hF] at this
  have hconv : ∀ y, Real.exp (φ y) ≤ 1 + (Real.exp 1 - 1) * φ y := fun y => by
    have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 1) (sub_nonneg.mpr (h1 y)) (h0 y)
      (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at this
    linarith
  have key : 𝔼 f ∈ F, (φ (f x) - Real.log (N * count F x (f x) / #F)) ≤ κ := by
    have h2 : ∀ f ∈ F, φ (f x) - Real.log (N * count F x (f x) / #F) ≤
        Real.exp (φ (f x)) / N * (#F / count F x (f x)) - 1 := fun f hf => by
      have hc := count_pos hf x
      have hp : (0 : ℝ) < N * count F x (f x) / #F := by positivity
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.exp (φ (f x)) /
        (N * count F x (f x) / #F) by positivity)
      rw [Real.log_div (Real.exp_pos _).ne' hp.ne', Real.log_exp] at this
      refine this.trans (le_of_eq ?_)
      field_simp
    refine (expect_le_expect h2).trans ?_
    rw [expect_sub_distrib, expect_const hF]
    have h3 := expect_fiber_weight hF (fun f => f x) fun y => Real.exp (φ y) / N
    simp only [count]
    rw [h3, sub_le_iff_le_add]
    calc _ ≤ ∑ y, Real.exp (φ y) / N :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => by positivity
      _ ≤ ∑ y, (1 + (Real.exp 1 - 1) * φ y) / N :=
          sum_le_sum fun y _ => by gcongr; exact hconv y
      _ = κ + 1 := by
          rw [← sum_div, sum_add_distrib, ← mul_sum, hκ]
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          field_simp
          ring
  rw [expect_sub_distrib] at key
  rcases min_choice (divergence F x) 1 with h | h <;> rw [h]
  · simp only [divergence]
    linarith
  · linarith

theorem divergence_nonneg {N : ℕ} {F : Finset (Fin N → Fin N)} (hF : F.Nonempty) (x : Fin N) :
    0 ≤ divergence F x := by
  have := expect_le hF x (fun _ => 0) (fun _ => le_rfl) fun _ => zero_le_one
  simp only [expect_const_zero, sum_const_zero, mul_zero, add_zero] at this
  exact this.trans (min_le_left _ _)

/-- The divergence at a point where all functions agree. -/
theorem divergence_of_const {N : ℕ} {F : Finset (Fin N → Fin N)} (hF : F.Nonempty) (x : Fin N)
    (h : ∀ f ∈ F, ∀ f' ∈ F, f x = f' x) : divergence F x = Real.log N := by
  have hF' : (0 : ℝ) < #F := by exact_mod_cast card_pos.mpr hF
  rw [divergence, expect_congr rfl fun f hf => show _ = Real.log N by
    have : count F x (f x) = #F := by
      rw [count, filter_true_of_mem fun f' hf' => h f' hf' f hf]
    rw [this, mul_div_cancel_right₀ _ hF'.ne'], expect_const hF]

theorem sum_min_le {N : ℕ} {F : Finset (Fin N → Fin N)} (hF : F.Nonempty) :
    ∑ x, min (divergence F x) 1 ≤ defect F :=
  (sum_le_sum fun _ _ => min_le_left _ _).trans (sum_divergence_le hF)

/-- With one common value the bounded divergences lose the logarithm of `N`. -/
theorem sum_min_le_of_const {N : ℕ} {F : Finset (Fin N → Fin N)} (hF : F.Nonempty) (e : Fin N)
    (h : ∀ f ∈ F, ∀ f' ∈ F, f e = f' e) :
    ∑ x, min (divergence F x) 1 ≤ defect F + (1 - Real.log N) := by
  have h1 := sum_divergence_le hF
  rw [← add_sum_erase _ _ (mem_univ e), divergence_of_const hF e h] at h1
  rw [← add_sum_erase _ _ (mem_univ e)]
  have h2 : ∑ x ∈ univ.erase e, min (divergence F x) 1 ≤ ∑ x ∈ univ.erase e, divergence F x :=
    sum_le_sum fun _ _ => min_le_left _ _
  linarith [min_le_right (divergence F e) 1]

theorem defect_univ {N : ℕ} : defect (univ : Finset (Fin N → Fin N)) = 0 := by
  simp [defect]

/-- Conditioning on a label does not change an average. -/
theorem expect_expect_fiber {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (t : ι → κ) (g : ι → ℝ) :
    𝔼 b ∈ s, 𝔼 a ∈ s with t a = t b, g a = 𝔼 b ∈ s, g b := by
  simp only [expect_eq_sum_div_card s]
  congr 1
  have h : ∀ b ∈ s, 𝔼 a ∈ s with t a = t b, g a =
      ∑ a ∈ s, if t a = t b then g a / #{a' ∈ s | t a' = t a} else 0 := fun b _ => by
    rw [expect_eq_sum_div_card, sum_div, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with hab
    · rw [hab]
    · rfl
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have hc : (#{a' ∈ s | t a' = t a} : ℝ) ≠ 0 := by
    have : 0 < #{a' ∈ s | t a' = t a} := card_pos.mpr ⟨a, by simp [ha]⟩
    positivity
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp only [eq_comm (a := t a)]
  field_simp

/-- Resampling one coordinate of a box does not change an average. -/
theorem expect_resample {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Type*} (F : ι → Finset β)
    (i : ι) (g : (ι → β) → ℝ) :
    𝔼 f ∈ Fintype.piFinset F, 𝔼 h ∈ F i, g (Function.update f i h) =
      𝔼 f ∈ Fintype.piFinset F, g f := by
  classical
  rw [← expect_expect_fiber (Fintype.piFinset F) (fun f => fun j : {j // j ≠ i} => f j) g]
  refine expect_congr rfl fun f hf => ?_
  rw [Fintype.mem_piFinset] at hf
  refine expect_nbij' (fun h => Function.update f i h) (fun f' => f' i) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    rw [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun j => ?_, funext fun j => by simp [j.2]⟩
    by_cases hj : j = i
    · subst hj; simpa using hh
    · simpa [hj] using hf j
  · intro f' hf'
    exact Fintype.mem_piFinset.mp (mem_filter.mp hf').1 i
  · intro h _
    simp
  · intro f' hf'
    have := (mem_filter.mp hf').2
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simpa [hj] using (congrFun this ⟨j, hj⟩).symm
  · intro h _
    rfl

end SSMComposition.Entropy
