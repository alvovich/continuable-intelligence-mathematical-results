import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace ProjectedShapley

/-- The finite value with the minimizer choosing a row first. -/
noncomputable def orderedValue {A B : Type*} (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty) (f : A → B → ℝ) : ℝ :=
  as.inf' ha fun a => bs.sup' hb (f a)

theorem orderedValue_mono {A B : Type*} {as : Finset A} {bs : Finset B}
    {ha : as.Nonempty} {hb : bs.Nonempty} {f g : A → B → ℝ}
    (h : ∀ a ∈ as, ∀ b ∈ bs, f a b ≤ g a b) :
    orderedValue as bs ha hb f ≤ orderedValue as bs ha hb g :=
  Finset.inf'_mono_fun fun a hva => Finset.sup'_mono_fun (h a hva)

private theorem sup'_shift {A : Type*} (as : Finset A) (ha : as.Nonempty)
    (f : A → ℝ) (c : ℝ) : as.sup' ha (fun a => f a + c) = as.sup' ha f + c := by
  apply le_antisymm
  · exact Finset.sup'_le ha _ fun a h => add_le_add_left (Finset.le_sup' f h) c
  · apply (le_sub_iff_add_le).mp
    exact Finset.sup'_le ha _ fun a h =>
      (le_sub_iff_add_le).mpr (Finset.le_sup' (fun b => f b + c) h)

private theorem inf'_shift {A : Type*} (as : Finset A) (ha : as.Nonempty)
    (f : A → ℝ) (c : ℝ) : as.inf' ha (fun a => f a + c) = as.inf' ha f + c := by
  apply le_antisymm
  · apply (sub_le_iff_le_add).mp
    exact Finset.le_inf' ha _ fun a h =>
      (sub_le_iff_le_add).mpr (Finset.inf'_le (fun b => f b + c) h)
  · exact Finset.le_inf' ha _ fun a h => add_le_add_left (Finset.inf'_le f h) c

theorem orderedValue_shift {A B : Type*} (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty) (f : A → B → ℝ) (c : ℝ) :
    orderedValue as bs ha hb (fun a b => f a b + c) =
      orderedValue as bs ha hb f + c := by
  simp only [orderedValue, sup'_shift, inf'_shift]

/-- The terminal payoff is evaluated at the transition's successor. -/
noncomputable def shapley {X A B : Type*} (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty) (reward : X → A → B → ℝ)
    (next : X → A → B → X) (w : X → ℝ) (x : X) : ℝ :=
  orderedValue as bs ha hb fun a b => reward x a b + w (next x a b)

theorem shapley_monotone {X A B : Type*} (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty) (reward : X → A → B → ℝ)
    (next : X → A → B → X) : Monotone (shapley as bs ha hb reward next) :=
  fun _ _ h x => orderedValue_mono fun a _ b _ => add_le_add_right (h (next x a b)) _

theorem shapley_shift {X A B : Type*} (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty) (reward : X → A → B → ℝ)
    (next : X → A → B → X) (w : X → ℝ) (c : ℝ) :
    shapley as bs ha hb reward next (fun x => w x + c) =
      fun x => shapley as bs ha hb reward next w x + c := by
  funext x
  simp only [shapley, ← add_assoc, orderedValue_shift]

/-- Restrict the starting point to the grid and round only the successor. -/
noncomputable def projected {X Y A B : Type*} (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty) (reward : X → A → B → ℝ)
    (next : X → A → B → X) (embed : Y → X) (round : X → Y) (w : Y → ℝ) :
    Y → ℝ :=
  shapley as bs ha hb (fun y => reward (embed y)) (fun y a b => round (next (embed y) a b)) w

theorem projection_residual {X Y A B : Type*} (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty) (reward : X → A → B → ℝ)
    (next : X → A → B → X) (embed : Y → X) (round : X → Y)
    (v : X → ℝ) (rho loss gain : ℝ)
    (heig : ∀ x, shapley as bs ha hb reward next v x = v x + rho)
    (hround : ∀ y a, a ∈ as → ∀ b, b ∈ bs →
      let x := next (embed y) a b
      v x - loss ≤ v (embed (round x)) ∧ v (embed (round x)) ≤ v x + gain)
    (y : Y) :
    v (embed y) + (rho - loss) ≤ projected as bs ha hb reward next embed round (v ∘ embed) y ∧
    projected as bs ha hb reward next embed round (v ∘ embed) y ≤
      v (embed y) + (rho + gain) := by
  let f : A → B → ℝ := fun a b => reward (embed y) a b + v (next (embed y) a b)
  have hf : orderedValue as bs ha hb f = v (embed y) + rho := heig (embed y)
  have hl : orderedValue as bs ha hb (fun a b => f a b + -loss) ≤
      projected as bs ha hb reward next embed round (v ∘ embed) y :=
    orderedValue_mono fun a hva b hvb => by
      dsimp [f, Function.comp_def]
      linarith [(hround y a hva b hvb).1]
  have hu : projected as bs ha hb reward next embed round (v ∘ embed) y ≤
      orderedValue as bs ha hb (fun a b => f a b + gain) :=
    orderedValue_mono fun a hva b hvb => by
      dsimp [f, Function.comp_def]
      linarith [(hround y a hva b hvb).2]
  rw [orderedValue_shift, hf] at hl hu
  exact ⟨by linarith, by linarith⟩

theorem iterate_comparison {Y : Type*} (G : (Y → ℝ) → Y → ℝ)
    (hmono : Monotone G)
    (hshift : ∀ (w : Y → ℝ) c, G (fun y => w y + c) = fun y => G w y + c)
    (u : Y → ℝ) (lower upper : ℝ)
    (hl : ∀ y, u y + lower ≤ G u y) (hu : ∀ y, G u y ≤ u y + upper)
    (n : ℕ) (y : Y) :
    u y + (n : ℝ) * lower ≤ (G^[n]) u y ∧
    (G^[n]) u y ≤ u y + (n : ℝ) * upper := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    have hb := hmono (show (fun z => u z + (n : ℝ) * lower) ≤ (G^[n]) u from fun z => (ih z).1) y
    have ht := hmono (show (G^[n]) u ≤ (fun z => u z + (n : ℝ) * upper) from fun z => (ih z).2) y
    rw [hshift] at hb ht
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    constructor
    · linarith [hl y]
    · linarith [hu y]

theorem finite_horizon_bracket {Y : Type*} (G : (Y → ℝ) → Y → ℝ)
    (hmono : Monotone G)
    (hshift : ∀ (w : Y → ℝ) c, G (fun y => w y + c) = fun y => G w y + c)
    (u : Y → ℝ) (lower upper umin umax : ℝ)
    (hl : ∀ y, u y + lower ≤ G u y) (hu : ∀ y, G u y ≤ u y + upper)
    (hmin : ∀ y, umin ≤ u y) (hmax : ∀ y, u y ≤ umax)
    (n : ℕ) (hn : 0 < n) (y : Y) :
    lower - (umax - umin) / (n : ℝ) ≤ (G^[n]) 0 y / (n : ℝ) ∧
    (G^[n]) 0 y / (n : ℝ) ≤ upper + (umax - umin) / (n : ℝ) := by
  have htranslate (c : ℝ) :
      ∀ k : ℕ, (G^[k]) (fun z => u z + c) = fun z => (G^[k]) u z + c := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply', ih, hshift]
  have hlow : (fun z => u z + -umax) ≤ (0 : Y → ℝ) := fun z => by
    change u z + -umax ≤ 0
    linarith [hmax z]
  have hhigh : (0 : Y → ℝ) ≤ (fun z => u z + -umin) := fun z => by
    change 0 ≤ u z + -umin
    linarith [hmin z]
  have hb := (hmono.iterate n) hlow y
  have ht := (hmono.iterate n) hhigh y
  rw [htranslate] at hb ht
  have hi := iterate_comparison G hmono hshift u lower upper hl hu n y
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · apply (le_div_iff₀ hnR).mpr
    rw [sub_mul, div_mul_cancel₀ _ hnR.ne']
    linarith [hi.1, hmin y]
  · apply (div_le_iff₀ hnR).mpr
    rw [add_mul, div_mul_cancel₀ _ hnR.ne']
    linarith [hi.2, hmax y]

end ProjectedShapley
