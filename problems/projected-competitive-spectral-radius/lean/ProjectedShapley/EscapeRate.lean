import ProjectedShapley.ConeSection
import ProjectedShapley.Projection

/-! # Chronological products and the original finite-horizon escape rate -/

open Set Filter Function
open scoped Topology BigOperators

namespace ProjectedShapley

variable {E A B X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Follow the given products chronologically. -/
def rawProduct (T : A → B → E →L[ℝ] E) (x : E) (word : List (A × B)) : E :=
  word.foldl (fun u ab => T ab.1 ab.2 u) x

/-- Normalize after each round, recording the exact unrounded reward. -/
noncomputable def normalizedProduct (r : X → A → B → ℝ) (next : X → A → B → X)
    (x : X) (word : List (A × B)) : ℝ × X :=
  word.foldl (fun p ab => (p.1 + r p.2 ab.1 ab.2, next p.2 ab.1 ab.2)) (0, x)

theorem rawProduct_eq_normalized (val : X → E) (T : A → B → E →L[ℝ] E)
    (r : X → A → B → ℝ) (next : X → A → B → X)
    (hT : ∀ x a b, T a b (val x) = (Real.exp (r x a b)) • val (next x a b))
    (x : X) (word : List (A × B)) :
    rawProduct T (val x) word =
      Real.exp (normalizedProduct r next x word).1 • val (normalizedProduct r next x word).2 := by
  unfold rawProduct normalizedProduct
  have h (word : List (A × B)) (p : ℝ × X) :
      word.foldl (fun u ab => T ab.1 ab.2 u) (Real.exp p.1 • val p.2) =
        (let z := word.foldl (fun p ab => (p.1 + r p.2 ab.1 ab.2, next p.2 ab.1 ab.2)) p
         Real.exp z.1 • val z.2) := by
    induction word generalizing p with
    | nil => rfl
    | cons ab word ih =>
      rw [List.foldl_cons, List.foldl_cons, map_smul, hT, smul_smul, ← Real.exp_add]
      exact ih (p.1 + r p.2 ab.1 ab.2, next p.2 ab.1 ab.2)
  simpa only [Prod.fst, Prod.snd, Real.exp_zero, one_smul] using h word (0, x)

theorem coneFunk_chronological (C : ProperCone ℝ E) (mass : E →L[ℝ] ℝ)
    (hmass : ∀ z ∈ C, 0 ≤ mass z)
    (val : X → E) (T : A → B → E →L[ℝ] E)
    (r : X → A → B → ℝ) (next : X → A → B → X)
    (hin : ∀ x, val x ∈ interior (C : Set E)) (hpos : ∀ x, 0 < mass (val x))
    (hT : ∀ x a b, T a b (val x) = (Real.exp (r x a b)) • val (next x a b))
    (x : X) (word : List (A × B)) :
    coneFunk C (rawProduct T (val x) word) (val x) =
      (normalizedProduct r next x word).1 +
        coneFunk C (val (normalizedProduct r next x word).2) (val x) := by
  rw [rawProduct_eq_normalized val T r next hT,
    coneFunk_smul_first C mass hmass (hin x) (hpos _) (hpos x) (Real.exp_pos _),
    Real.log_exp]

/-- The terminal correction remains bounded under the same ordered finite game. -/
theorem escape_value_tendsto (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty)
    (r : X → A → B → ℝ) (next : X → A → B → X)
    (v : X → ℝ) (ρ lo hi : ℝ)
    (he : ∀ x, shapley as bs ha hb r next v x = v x + ρ)
    (hvlo : ∀ x, lo ≤ v x) (hvhi : ∀ x, v x ≤ hi)
    (tail : X → ℝ) (D : ℝ) (ht : ∀ x, 0 ≤ tail x ∧ tail x ≤ D) (x₀ : X) :
    Tendsto (fun n : ℕ => ((shapley as bs ha hb r next)^[n]) tail x₀ / (n : ℝ))
      atTop (𝓝 ρ) := by
  let F := shapley as bs ha hb r next
  have hmono := shapley_monotone as bs ha hb r next
  have hshift := shapley_shift as bs ha hb r next
  have hl : (fun x => v x + -hi) ≤ tail := fun x => by linarith [hvhi x, (ht x).1]
  have hu : tail ≤ (fun x => v x + (D - lo)) := fun x => by linarith [hvlo x, (ht x).2]
  have hconst (c : ℝ) (n : ℕ) : (F^[n]) (fun x => v x + c) =
      fun x => (F^[n]) v x + c := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, F, hshift]
  have hest (n : ℕ) (hn : 0 < n) :
      ρ + (v x₀ - hi) / (n : ℝ) ≤ (F^[n]) tail x₀ / (n : ℝ) ∧
      (F^[n]) tail x₀ / (n : ℝ) ≤ ρ + (v x₀ + (D - lo)) / (n : ℝ) := by
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h₁ := hmono.iterate n hl x₀
    have h₂ := hmono.iterate n hu x₀
    change (F^[n]) (fun x => v x + -hi) x₀ ≤ (F^[n]) tail x₀ at h₁
    change (F^[n]) tail x₀ ≤ (F^[n]) (fun x => v x + (D - lo)) x₀ at h₂
    rw [hconst] at h₁ h₂
    have hb := iterate_comparison F hmono hshift v ρ ρ
      (fun x => (he x).ge) (fun x => (he x).le) n x₀
    constructor
    · apply (le_div_iff₀ hn').mpr
      rw [add_mul, div_mul_cancel₀ _ hn'.ne']
      linarith [hb.1]
    · apply (div_le_iff₀ hn').mpr
      rw [add_mul, div_mul_cancel₀ _ hn'.ne']
      linarith [hb.2]
  have hz (c : ℝ) : Tendsto (fun n : ℕ => ρ + c / (n : ℝ)) atTop (𝓝 ρ) := by
    have h : Tendsto (fun n : ℕ => c * (n : ℝ)⁻¹) atTop (𝓝 (c * 0)) :=
      tendsto_const_nhds.mul tendsto_inv_atTop_nhds_zero_nat
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using tendsto_const_nhds.add h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hz (v x₀ - hi)) (hz (v x₀ + (D - lo)))
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn using (hest n hn).1
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn using (hest n hn).2

end ProjectedShapley
