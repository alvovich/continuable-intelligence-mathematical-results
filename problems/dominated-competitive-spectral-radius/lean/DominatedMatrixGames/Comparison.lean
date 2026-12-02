import DominatedMatrixGames.Blocks
import Mathlib.Data.List.Forall2

namespace DominatedMatrixGames

noncomputable section

open Set Filter Topology

variable {A B A' B' : Type*} [Nonempty A] [Nonempty B] [Nonempty A'] [Nonempty B']

/-- A relation is available in both directions between two move sets. -/
def Matches {X Y : Type*} (R : X → Y → Prop) : Prop :=
  (∀ x, ∃ y, R x y) ∧ (∀ y, ∃ x, R x y)

omit [Nonempty A] [Nonempty B'] in
theorem ordered_stage_le {R : A → A' → Prop} {S : B → B' → Prop}
    {f : A → B → ℝ} {g : A' → B' → ℝ} {l₁ u₁ l₂ u₂ : ℝ}
    (hf : ∀ a b, l₁ ≤ f a b ∧ f a b ≤ u₁) (hg : ∀ a b, l₂ ≤ g a b ∧ g a b ≤ u₂)
    (ha : ∀ a', ∃ a, R a a') (hb : ∀ b, ∃ b', S b b')
    (h : ∀ a a' b b', R a a' → S b b' → f a b ≤ g a' b') :
    (⨅ a : A, ⨆ b : B, f a b) ≤ (⨅ a' : A', ⨆ b' : B', g a' b') := by
  have huf (a : A) : BddAbove (range (f a)) :=
    ⟨u₁, by rintro _ ⟨b, rfl⟩; exact (hf a b).2⟩
  have hug (a' : A') : BddAbove (range (g a')) :=
    ⟨u₂, by rintro _ ⟨b, rfl⟩; exact (hg a' b).2⟩
  have hlf : BddBelow (range fun a : A => ⨆ b : B, f a b) := by
    refine ⟨l₁, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact le_ciSup_of_le (huf a) (Classical.choice ‹Nonempty B›) ((hf a _).1)
  apply le_ciInf
  intro a'
  obtain ⟨a, har⟩ := ha a'
  apply (ciInf_le hlf a).trans
  apply ciSup_le
  intro b
  obtain ⟨b', hbr⟩ := hb b
  exact (h a a' b b' har hbr).trans (le_ciSup (hug a') b')

/-- Min's move is matched backwards and Max's response forwards for this inequality. -/
theorem paired_value_le {R : A → A' → Prop} {S : B → B' → Prop}
    {n : ℕ} {f : List (A × B) → ℝ} {g : List (A' × B') → ℝ} {l₁ u₁ l₂ u₂ : ℝ}
    (hf : BoundedAt n f l₁ u₁) (hg : BoundedAt n g l₂ u₂)
    (ha : ∀ a', ∃ a, R a a') (hb : ∀ b, ∃ b', S b b')
    (h : ∀ w w', w.length = n →
      List.Forall₂ (fun r r' => R r.1 r'.1 ∧ S r.2 r'.2) w w' → f w ≤ g w') :
    value A B n f ≤ value A' B' n g := by
  induction n generalizing f g with
  | zero => exact h [] [] rfl .nil
  | succ n ih =>
    change (⨅ a : A, ⨆ b : B, value A B n (fun w => f ((a, b) :: w))) ≤
      (⨅ a' : A', ⨆ b' : B', value A' B' n (fun w => g ((a', b') :: w)))
    refine ordered_stage_le (fun a b => value_bounds (fun w hw => hf ((a, b) :: w)
      (by simp [hw]))) (fun a' b' => value_bounds (fun w hw => hg ((a', b') :: w)
      (by simp [hw]))) ha hb ?_
    intro a a' b b' har hbr
    exact ih (fun w hw => hf ((a, b) :: w) (by simp [hw]))
      (fun w hw => hg ((a', b') :: w) (by simp [hw]))
      (fun w w' hw hww' => h ((a, b) :: w) ((a', b') :: w') (by simp [hw])
        (.cons ⟨har, hbr⟩ hww'))

theorem paired_value_abs_le {R : A → A' → Prop} {S : B → B' → Prop}
    {n : ℕ} {f : List (A × B) → ℝ} {g : List (A' × B') → ℝ} {l₁ u₁ l₂ u₂ δ : ℝ}
    (hf : BoundedAt n f l₁ u₁) (hg : BoundedAt n g l₂ u₂)
    (ha : Matches R) (hb : Matches S)
    (h : ∀ w w', w.length = n →
      List.Forall₂ (fun r r' => R r.1 r'.1 ∧ S r.2 r'.2) w w' → |f w - g w'| ≤ δ) :
    |value A B n f - value A' B' n g| ≤ δ := by
  have hf' : BoundedAt n (fun w => f w + δ) (l₁ + δ) (u₁ + δ) := by
    intro w hw
    exact ⟨by dsimp only; linarith [(hf w hw).1], by dsimp only; linarith [(hf w hw).2]⟩
  have hg' : BoundedAt n (fun w => g w + δ) (l₂ + δ) (u₂ + δ) := by
    intro w hw
    exact ⟨by dsimp only; linarith [(hg w hw).1], by dsimp only; linarith [(hg w hw).2]⟩
  have hupper := paired_value_le hf hg' ha.2 hb.1 fun w w' hw hww' => by
    linarith [(abs_le.mp (h w w' hw hww')).2]
  have hlower := paired_value_le (R := fun a' a => R a a') (S := fun b' b => S b b')
    hg hf' ha.1 hb.2 fun w' w hw' hww' => by
      have hlen : w.length = n := hww'.length_eq.symm.trans hw'
      linarith [(abs_le.mp (h w w' hlen hww'.flip)).1]
  rw [value_add_const hg] at hupper
  rw [value_add_const hf] at hlower
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem paired_rate_abs_le {R : A → A' → Prop} {S : B → B' → Prop}
    (P : WordPayoff A B) (Q : WordPayoff A' B') (ha : Matches R) (hb : Matches S)
    (hδ : ℝ)
    (h : ∀ w w', List.Forall₂ (fun r r' => R r.1 r'.1 ∧ S r.2 r'.2) w w' →
      |P.score w - Q.score w'| ≤ w.length * hδ) :
    |P.rate - Q.rate| ≤ hδ := by
  have hle : ∀ᶠ n : ℕ in atTop, |P.finiteValue n / n - Q.finiteValue n / n| ≤ hδ := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    have hV := paired_value_abs_le (P.boundedAt n) (Q.boundedAt n) ha hb
      (fun w w' hw hww' => hw ▸ h w w' hww')
    rw [← sub_div, abs_div, abs_of_pos hnR, div_le_iff₀ hnR]
    simpa only [WordPayoff.finiteValue, mul_comm hδ] using hV
  exact le_of_tendsto ((P.mean_tendsto.sub Q.mean_tendsto).abs) hle

end

end DominatedMatrixGames
