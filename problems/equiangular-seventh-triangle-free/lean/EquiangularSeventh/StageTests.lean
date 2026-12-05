import EquiangularSeventh.TreeTests

/-!
# Stage tests: the star and the double star

The tests of `TreeTests` on the star and on the double star, made strict by one more vertex.
-/

namespace EquiangularSeventh.BallTests

open Finset Matrix

section Stage

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- **Strict star test from one more vertex:** `deg r ≤ 8`. -/
theorem star_test_plus (r w s : V) (hw : ¬ (w = r ∨ G.Adj r w)) (hs : s = r ∨ G.Adj r s)
    (hsw : G.Adj s w)
    (hball : ∀ y : V → ℝ, (∀ x, y x ≠ 0 → (x = r ∨ G.Adj r x) ∨ x = w) →
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 3 * (y ⬝ᵥ y)) : G.degree r ≤ 8 := by
  classical
  have hzs : 0 < push (hproj r) (sphi G r) s := by
    rcases hs with h | h
    · rw [h]
      exact push_pos (hproj r) _ none (by simp [sphi])
    · exact push_pos (hproj r) _ (some (Sum.inl s)) (by simp [sphi, h])
  have h1 := strict_of_plus G _ (fun x => x = r ∨ G.Adj r x) w s (star_support G r) hw
    (fun x => Real.sqrt_nonneg _) hzs hsw hball
  have h2 := star_gap G r
  have h3 : (G.degree r : ℝ) < 9 := by linarith
  have h4 : G.degree r < 9 := by exact_mod_cast h3
  omega

open Classical in
/-- The depth-one half-tree vector: `p` at the root, `p / 3` at each child. -/
noncomputable def hphi1 (r : V) (ok : V → Prop) (p : ℝ) : Node V → ℝ
  | none => p
  | some (Sum.inl x) => if G.Adj r x ∧ ok x then p / 3 else 0
  | some (Sum.inr _) => 0

open Classical in
theorem half_term1 (r : V) (ok : V → Prop) (p : ℝ) (x : V) :
    2 * (if G.Adj r x ∧ ok x then hphi1 G r ok p none * hphi1 G r ok p (some (Sum.inl x)) else 0) +
      2 * ∑ y, (if (G.Adj r x ∧ ok x) ∧ G.Adj x y ∧ y ≠ r then
        hphi1 G r ok p (some (Sum.inl x)) * hphi1 G r ok p (some (Sum.inr (x, y))) else 0) -
      3 * hphi1 G r ok p (some (Sum.inl x)) ^ 2 -
      3 * ∑ y, hphi1 G r ok p (some (Sum.inr (x, y))) ^ 2 =
    p ^ 2 / 3 * (if G.Adj r x ∧ ok x then 1 else 0) := by
  have e1 : ∀ y, (if (G.Adj r x ∧ ok x) ∧ G.Adj x y ∧ y ≠ r then
      hphi1 G r ok p (some (Sum.inl x)) * hphi1 G r ok p (some (Sum.inr (x, y))) else 0) = 0 := by
    intro y
    simp [hphi1]
  have e2 : ∀ y, hphi1 G r ok p (some (Sum.inr (x, y))) ^ 2 = 0 := by
    intro y
    simp [hphi1]
  rw [Finset.sum_congr rfl fun y _ => e1 y, Finset.sum_congr rfl fun y _ => e2 y]
  by_cases hA : G.Adj r x ∧ ok x
  · simp only [hphi1, if_pos hA]
    simp
    ring
  · simp only [hphi1, if_neg hA]
    simp

open Classical in
omit [DecidableEq V] in
theorem half_diff1 (r : V) (ok : V → Prop) (p : ℝ) :
    2 * ∑ a, ∑ b, (if hrel G r ok a b then hphi1 G r ok p a * hphi1 G r ok p b else 0) -
      3 * ∑ a, hphi1 G r ok p a ^ 2 =
    p ^ 2 * ((∑ x, (if G.Adj r x ∧ ok x then (1 : ℝ) else 0)) / 3 - 3) := by
  classical
  rw [hrel_sum, hnorm_sum, combine, Finset.sum_congr rfl fun x _ => half_term1 G r ok p x,
    ← Finset.mul_sum]
  simp only [hphi1]
  ring

omit [DecidableEq V] in
theorem sum_one_erase (u v : V) (huv : G.Adj u v) (inst : ∀ x, Decidable (G.Adj u x ∧ x ≠ v)) :
    ∑ x, @ite _ (G.Adj u x ∧ x ≠ v) (inst x) (1 : ℝ) 0 = (G.degree u : ℝ) - 1 := by
  classical
  have hf : (G.neighborFinset u).erase v = univ.filter (fun x => G.Adj u x ∧ x ≠ v) := by
    ext x
    simp [and_comm]
  have e : ∑ x, @ite _ (G.Adj u x ∧ x ≠ v) (inst x) (1 : ℝ) 0 =
      ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) := by
    rw [hf, Finset.sum_filter]
  have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).2 huv
  have hd1 : 1 ≤ G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.2 ⟨v, hv⟩
  rw [e, Finset.sum_const, Finset.card_erase_of_mem hv, SimpleGraph.card_neighborFinset_eq_degree,
    nsmul_eq_mul, mul_one, Nat.cast_sub hd1, Nat.cast_one]

/-- The double-star vector on the edge tree of depth one. -/
noncomputable def ephi1 (u v : V) (p q : ℝ) : Bool × Node V → ℝ
  | (true, a) => hphi1 G u (fun x => x ≠ v) p a
  | (false, a) => hphi1 G v (fun x => x ≠ u) q a

theorem dstar_gap (u v : V) (huv : G.Adj u v) (p q : ℝ) :
    2 * p * q + p ^ 2 * (((G.degree u : ℝ) - 1) / 3 - 3) +
        q ^ 2 * (((G.degree v : ℝ) - 1) / 3 - 3) ≤
      push (eproj u v) (ephi1 G u v p q) ⬝ᵥ (G.adjMatrix ℝ *ᵥ push (eproj u v) (ephi1 G u v p q)) -
        3 * (push (eproj u v) (ephi1 G u v p q) ⬝ᵥ push (eproj u v) (ephi1 G u v p q)) := by
  have hq := push_quad G (erel G u v) (eproj u v) (erel_cov G u v huv) (erel_anti G u v)
    (erel_inj G u v) (ephi1 G u v p q)
  have hu := half_diff1 G u (fun x => x ≠ v) p
  have hv := half_diff1 G v (fun x => x ≠ u) q
  beta_reduce at hu hv
  erw [sum_one_erase G u v huv] at hu
  erw [sum_one_erase G v u huv.symm] at hv
  have hs := erel_sum G u v (ephi1 G u v p q)
  have hn := enorm_sum (ephi1 G u v p q)
  have e1 : ephi1 G u v p q (true, none) = p := rfl
  have e2 : ephi1 G u v p q (false, none) = q := rfl
  rw [e1, e2] at hs
  change _ = ∑ a, ∑ b, (if hrel G u (fun x => x ≠ v) a b then
      hphi1 G u (fun x => x ≠ v) p a * hphi1 G u (fun x => x ≠ v) p b else 0) +
    ∑ a, ∑ b, (if hrel G v (fun x => x ≠ u) a b then
      hphi1 G v (fun x => x ≠ u) q a * hphi1 G v (fun x => x ≠ u) q b else 0) + p * q at hs
  change _ = ∑ a, hphi1 G u (fun x => x ≠ v) p a ^ 2 + ∑ a, hphi1 G v (fun x => x ≠ u) q a ^ 2 at hn
  rw [push_dot, dot_eq_sum_sq, hn]
  rw [hs] at hq
  linarith

theorem dstar_support (u v : V) (p q : ℝ) (w : V)
    (hw : push (eproj u v) (ephi1 G u v p q) w ≠ 0) :
    (w = u ∨ G.Adj u w) ∨ (w = v ∨ G.Adj v w) := by
  obtain ⟨⟨_ | _, a⟩, ha, hφa⟩ := push_support _ _ w hw
  · right
    rcases a with _ | (x | ⟨x, y⟩)
    · exact Or.inl ha.symm
    · have hx : G.Adj v x := by
        by_contra hn
        apply hφa
        simp [ephi1, hphi1, hn]
      exact Or.inr (ha ▸ hx)
    · exact absurd (by simp [ephi1, hphi1]) hφa
  · left
    rcases a with _ | (x | ⟨x, y⟩)
    · exact Or.inl ha.symm
    · have hx : G.Adj u x := by
        by_contra hn
        apply hφa
        simp [ephi1, hphi1, hn]
      exact Or.inr (ha ▸ hx)
    · exact absurd (by simp [ephi1, hphi1]) hφa

theorem dstar_pos (u v : V) (q : ℝ) (hq : q ≠ 0) (s : V)
    (hs : (s = u ∨ G.Adj u s) ∨ (s = v ∨ G.Adj v s)) :
    0 < push (eproj u v) (ephi1 G u v 1 q) s := by
  have T0 : 0 < push (eproj u v) (ephi1 G u v 1 q) u :=
    push_pos (eproj u v) _ (true, none) (by simp [ephi1, hphi1])
  have F0 : 0 < push (eproj u v) (ephi1 G u v 1 q) v :=
    push_pos (eproj u v) _ (false, none) (by simpa [ephi1, hphi1] using hq)
  have T1 : ∀ x, G.Adj u x → x ≠ v → 0 < push (eproj u v) (ephi1 G u v 1 q) x := by
    intro x hx hxv
    refine push_pos (eproj u v) _ (true, some (Sum.inl x)) ?_
    simp only [ephi1, hphi1, if_pos (And.intro hx hxv)]
    norm_num
  have F1 : ∀ x, G.Adj v x → x ≠ u → 0 < push (eproj u v) (ephi1 G u v 1 q) x := by
    intro x hx hxu
    refine push_pos (eproj u v) _ (false, some (Sum.inl x)) ?_
    simp only [ephi1, hphi1, if_pos (And.intro hx hxu)]
    exact div_ne_zero hq (by norm_num)
  rcases hs with (h | h) | (h | h)
  · rw [h]
    exact T0
  · by_cases hsv : s = v
    · rw [hsv]
      exact F0
    · exact T1 s h hsv
  · rw [h]
    exact F0
  · by_cases hsu : s = u
    · rw [hsu]
      exact T0
    · exact F1 s h hsu

omit [DecidableEq V] in
/-- **Strict double-star test from one more vertex:** `(10 - d_u)(10 - d_v) > 9`. -/
theorem dstar_test_plus (u v w s : V) (huv : G.Adj u v)
    (hw : ¬ ((w = u ∨ G.Adj u w) ∨ (w = v ∨ G.Adj v w)))
    (hs : (s = u ∨ G.Adj u s) ∨ (s = v ∨ G.Adj v s)) (hsw : G.Adj s w) (hdu : G.degree u ≤ 9)
    (hball : ∀ y : V → ℝ, (∀ x, y x ≠ 0 → ((x = u ∨ G.Adj u x) ∨ (x = v ∨ G.Adj v x)) ∨ x = w) →
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 3 * (y ⬝ᵥ y)) :
    9 < (10 - (G.degree u : ℝ)) * (10 - G.degree v) := by
  classical
  have hdu' : (G.degree u : ℝ) ≤ 9 := by exact_mod_cast hdu
  have hq : (10 - (G.degree u : ℝ)) / 3 ≠ 0 := by
    apply div_ne_zero _ (by norm_num)
    linarith
  have h1 := strict_of_plus G _ (fun x => (x = u ∨ G.Adj u x) ∨ (x = v ∨ G.Adj v x)) w s
    (dstar_support G u v 1 _) hw (fun x => Real.sqrt_nonneg _) (dstar_pos G u v _ hq s hs) hsw hball
  have h2 := dstar_gap G u v huv 1 ((10 - (G.degree u : ℝ)) / 3)
  have h3 : (10 - (G.degree u : ℝ)) / 3 * (1 - (10 - G.degree u) * (10 - G.degree v) / 9) < 0 := by
    nlinarith [h1, h2]
  have h4 : 0 < (10 - (G.degree u : ℝ)) / 3 := by linarith
  by_contra hne
  push Not at hne
  have : 0 ≤ (10 - (G.degree u : ℝ)) / 3 * (1 - (10 - G.degree u) * (10 - G.degree v) / 9) := by
    apply mul_nonneg h4.le
    linarith
  linarith

end Stage

end EquiangularSeventh.BallTests
