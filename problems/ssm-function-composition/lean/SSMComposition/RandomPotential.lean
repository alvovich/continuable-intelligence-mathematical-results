import SSMComposition.RandomEntropy

set_option autoImplicit false

/-!
# The potential induction

Tables `f_0, …, f_K` on `[N]` and summaries `σ ℓ i f` of layer `ℓ` on block `i` with the dependence
of an SSM. A predictor that sees all summaries of the layers below `K` and one value of the last
table answers `f_K(⋯ f_0(o))` correctly on a fraction of at most
`(e - 1) / N (Σ_{ℓ < K} (K - ℓ) c_ℓ + 2)` of the table families, where `ln` of the number of
summaries of layer `ℓ` on the blocks after the first is at most `c_ℓ`.
-/

namespace SSMComposition.Potential

open Finset Entropy
open scoped BigOperators

/-- A family of `K + 1` tables. -/
abbrev Tables (N K : ℕ) := Fin (K + 1) → Fin N → Fin N

/-- The pointers: `o`, `f_0(o)`, `f_1(f_0(o))`, …. -/
def walk {N K : ℕ} (o : Fin N) (f : Tables N K) : ℕ → Fin N
  | 0 => o
  | i + 1 => if hi : i < K + 1 then f ⟨i, hi⟩ (walk o f i) else walk o f i

theorem walk_congr {N K : ℕ} (o : Fin N) {f f' : Tables N K} :
    ∀ i, (∀ j : Fin (K + 1), (j : ℕ) < i → f j = f' j) → walk o f i = walk o f' i
  | 0, _ => rfl
  | i + 1, h => by
    simp only [walk, walk_congr o i fun j hj => h j (by omega)]
    split_ifs with hi
    · rw [h ⟨i, hi⟩ (by simp)]
    · rfl

/-- The defect, corrected for the one known value of the last table. -/
noncomputable def cost {N K : ℕ} (j : Fin (K + 1)) (F : Finset (Fin N → Fin N)) : ℝ :=
  defect F + if j = Fin.last K then 1 - Real.log N else 0

theorem sum_min_le_cost {N K : ℕ} {F : Finset (Fin N → Fin N)} (hF : F.Nonempty) (e : Fin N)
    (j : Fin (K + 1)) (h : j = Fin.last K → ∀ f ∈ F, ∀ f' ∈ F, f e = f' e) :
    ∑ x, min (divergence F x) 1 ≤ cost j F := by
  rw [cost]
  split_ifs with hj
  · exact sum_min_le_of_const hF e (h hj)
  · rw [add_zero]
    exact sum_min_le hF

theorem cost_nonneg {N K : ℕ} {F : Finset (Fin N → Fin N)} (hF : F.Nonempty) (e : Fin N)
    (j : Fin (K + 1)) (h : j = Fin.last K → ∀ f ∈ F, ∀ f' ∈ F, f e = f' e) : 0 ≤ cost j F :=
  (sum_nonneg fun x _ => le_min (divergence_nonneg hF x) zero_le_one).trans
    (sum_min_le_cost hF e j h)

section

variable {N K : ℕ} {Λ : Type*} (σ : ℕ → Fin (K + 1) → Tables N K → Λ) (o e : Fin N)

/-- The stage `i`: the tables before `i` are known, the layers below `i` have one summary on each
block, one value of the last table is known. -/
structure Stage (i : ℕ) (F : Fin (K + 1) → Finset (Fin N → Fin N)) : Prop where
  nonempty : ∀ j, (F j).Nonempty
  known : ∀ f ∈ Fintype.piFinset F, ∀ f' ∈ Fintype.piFinset F,
    ∀ j : Fin (K + 1), (j : ℕ) < i → f j = f' j
  layers : ∀ f ∈ Fintype.piFinset F, ∀ f' ∈ Fintype.piFinset F, ∀ ℓ < i, ∀ j, σ ℓ j f = σ ℓ j f'
  last : ∀ h ∈ F (Fin.last K), ∀ h' ∈ F (Fin.last K), h e = h' e

open Classical in
/-- The label of a table at the passage from stage `i` to stage `i + 1`. -/
noncomputable def label (i : ℕ) (f₀ : Tables N K) (j : Fin (K + 1)) (h : Fin N → Fin N) :
    (Fin N → Fin N) ⊕ Λ :=
  if (j : ℕ) ≤ i then Sum.inl h else Sum.inr (σ i j (Function.update f₀ j h))

open Classical in
/-- The tables with the same label. -/
noncomputable def cell (i : ℕ) (f₀ : Tables N K) (F : Fin (K + 1) → Finset (Fin N → Fin N))
    (f : Tables N K) (j : Fin (K + 1)) : Finset (Fin N → Fin N) :=
  {h ∈ F j | label σ i f₀ j h = label σ i f₀ j (f j)}

variable {σ}

open Classical in
theorem Stage.cell {i : ℕ} {F : Fin (K + 1) → Finset (Fin N → Fin N)}
    (dep : ∀ ℓ i f f', f i = f' i → (∀ ℓ' < ℓ, ∀ i' < i, σ ℓ' i' f = σ ℓ' i' f') →
      σ ℓ i f = σ ℓ i f')
    (hF : Stage σ e i F) {f₀ f : Tables N K} (h₀ : f₀ ∈ Fintype.piFinset F)
    (hf : f ∈ Fintype.piFinset F) : Stage σ e (i + 1) (cell σ i f₀ F f) := by
  have sub : ∀ g ∈ Fintype.piFinset (Potential.cell σ i f₀ F f), g ∈ Fintype.piFinset F :=
    fun g hg => Fintype.mem_piFinset.mpr fun j =>
      (mem_filter.mp (Fintype.mem_piFinset.mp hg j)).1
  have lab : ∀ g ∈ Fintype.piFinset (Potential.cell σ i f₀ F f), ∀ j,
      label σ i f₀ j (g j) = label σ i f₀ j (f j) :=
    fun g hg j => (mem_filter.mp (Fintype.mem_piFinset.mp hg j)).2
  have eqn : ∀ g ∈ Fintype.piFinset (Potential.cell σ i f₀ F f), ∀ j : Fin (K + 1), (j : ℕ) ≤ i →
      g j = f j := fun g hg j hj => by
    have := lab g hg j
    simpa [label, hj] using this
  have sig : ∀ g ∈ Fintype.piFinset (Potential.cell σ i f₀ F f), ∀ j : Fin (K + 1),
      ¬ (j : ℕ) ≤ i → σ i j g = σ i j (Function.update f₀ j (f j)) := fun g hg j hj => by
    have h1 := lab g hg j
    simp only [label, hj, if_false, Sum.inr.injEq] at h1
    rw [← h1]
    refine dep _ _ _ _ (by simp) fun ℓ' hℓ i' _ => hF.layers _ (sub g hg) _ ?_ _ hℓ _
    rw [Fintype.mem_piFinset] at h₀ ⊢
    intro j'
    by_cases hj' : j' = j
    · subst hj'
      simpa using Fintype.mem_piFinset.mp (sub g hg) j'
    · simpa [hj'] using h₀ j'
  refine ⟨fun j => ⟨f j, mem_filter.mpr ⟨Fintype.mem_piFinset.mp hf j, rfl⟩⟩, ?_, ?_, ?_⟩
  · intro g hg g' hg' j hj
    rw [eqn g hg j (by omega), eqn g' hg' j (by omega)]
  · intro g hg g' hg' ℓ hℓ j
    by_cases hℓi : ℓ < i
    · exact hF.layers g (sub g hg) g' (sub g' hg') ℓ hℓi j
    obtain rfl : ℓ = i := by omega
    by_cases hj : (j : ℕ) ≤ ℓ
    · exact dep _ _ _ _ ((eqn g hg j hj).trans (eqn g' hg' j hj).symm) fun ℓ' hℓ' i' _ =>
        hF.layers g (sub g hg) g' (sub g' hg') ℓ' hℓ' i'
    · exact (sig g hg j hj).trans (sig g' hg' j hj).symm
  · intro h hh h' hh'
    exact hF.last h (mem_filter.mp hh).1 h' (mem_filter.mp hh').1

/-- The average of a function of one coordinate. -/
theorem expect_coordinate {ι β : Type*} [Fintype ι] [DecidableEq ι] (F : ι → Finset β)
    (hF : ∀ j, (F j).Nonempty) (i : ι) (g : β → ℝ) :
    𝔼 f ∈ Fintype.piFinset F, g (f i) = 𝔼 h ∈ F i, g h := by
  have h := expect_resample F i fun f => g (f i)
  simp only [Function.update_self] at h
  rw [← h, expect_const (Fintype.piFinset_nonempty.mpr hF)]

open Classical in
/-- The potential bound at a stage. -/
theorem potential {V : ℕ → Finset Λ} {c : ℕ → ℝ}
    (dep : ∀ ℓ i f f', f i = f' i → (∀ ℓ' < ℓ, ∀ i' < i, σ ℓ' i' f = σ ℓ' i' f') →
      σ ℓ i f = σ ℓ i f')
    (mem : ∀ ℓ i f, 0 < i → σ ℓ i f ∈ V ℓ) (card : ∀ ℓ, Real.log #(V ℓ) ≤ c ℓ)
    (pred : Tables N K → ℕ)
    (hpred : ∀ f f', f (Fin.last K) e = f' (Fin.last K) e → (∀ ℓ < K, ∀ i, σ ℓ i f = σ ℓ i f') →
      pred f = pred f') :
    ∀ r i : ℕ, (hi : i + r = K) → ∀ F : Fin (K + 1) → Finset (Fin N → Fin N), Stage σ e i F →
      ∀ f₀ ∈ Fintype.piFinset F,
        𝔼 f ∈ Fintype.piFinset F, (if pred f = walk o f (K + 1) then (1 : ℝ) else 0) ≤
          min (divergence (F ⟨i, by omega⟩) (walk o f₀ i)) 1 + (Real.exp 1 - 1) / N *
            (∑ j with i < (j : Fin (K + 1)).val, cost j (F j) +
              ∑ ℓ ∈ Ico i K, ((K : ℝ) - ℓ) * c ℓ + 1) := by
  have hN : 0 < N := o.pos
  have hκ : 0 ≤ (Real.exp 1 - 1) / N := by
    have : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    positivity
  have hc : ∀ ℓ, 0 ≤ c ℓ := fun ℓ => (Real.log_natCast_nonneg _).trans (card ℓ)
  intro r
  induction r with
  | zero =>
    rintro i rfl F hF f₀ h₀
    have hw : ∀ f ∈ Fintype.piFinset F,
        (if pred f = walk o f (i + 1) then (1 : ℝ) else 0) =
          if pred f₀ = (f (Fin.last i) (walk o f₀ i)) then 1 else 0 := fun f hf => by
      rw [hpred f f₀ (hF.last _ (Fintype.mem_piFinset.mp hf _) _ (Fintype.mem_piFinset.mp h₀ _))
        fun ℓ hℓ j => hF.layers f hf f₀ h₀ ℓ hℓ j]
      rw [walk, dif_pos (by omega), walk_congr o i fun j hj => hF.known f hf f₀ h₀ j hj]
      rfl
    rw [expect_congr rfl hw, expect_coordinate F hF.nonempty (Fin.last i)
      fun h => if pred f₀ = (h (walk o f₀ i)) then (1 : ℝ) else 0]
    refine (Entropy.expect_le (hF.nonempty _) (walk o f₀ i)
      (fun y => if pred f₀ = y then (1 : ℝ) else 0) (fun y => by split_ifs <;> norm_num)
      fun y => by split_ifs <;> norm_num).trans ?_
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hκ)
    have h1 : ∑ y : Fin N, (if pred f₀ = y then (1 : ℝ) else 0) ≤ 1 := by
      rw [sum_boole]
      have : #{y : Fin N | pred f₀ = y} ≤ 1 := card_le_one.mpr fun a ha b hb => Fin.ext <| by
        rw [← (mem_filter.mp ha).2, ← (mem_filter.mp hb).2]
      exact_mod_cast this
    have h2 : 0 ≤ ∑ j with i < (j : Fin (i + 1)).val, cost j (F j) :=
      sum_nonneg fun j _ => cost_nonneg (hF.nonempty j) e j fun hj => by subst hj; exact hF.last
    simp only [Ico_self, sum_empty, add_zero]
    linarith
  | succ r ih =>
    intro i hi F hF f₀ h₀
    set B := Fintype.piFinset F with hB
    have hBne : B.Nonempty := ⟨f₀, h₀⟩
    set i' : Fin (K + 1) := ⟨i + 1, by omega⟩ with hi'
    set i₀ : Fin (K + 1) := ⟨i, by omega⟩ with hi₀
    set κ := (Real.exp 1 - 1) / N with hκd
    set x := walk o f₀ i with hx
    let C : Tables N K → Fin (K + 1) → Finset (Fin N → Fin N) := cell σ i f₀ F
    have hS : ∀ f ∈ B, Stage σ e (i + 1) (C f) := fun f hf => hF.cell e dep h₀ hf
    have hbox : ∀ f, Fintype.piFinset (C f) =
        {g ∈ B | (fun j => label σ i f₀ j (g j)) = fun j => label σ i f₀ j (f j)} := fun f => by
      ext g
      simp only [C, cell, Fintype.mem_piFinset, mem_filter, hB, funext_iff, forall_and]
    -- the passage to the next stage
    rw [← expect_expect_fiber B (fun g j => label σ i f₀ j (g j))]
    have step : ∀ f ∈ B, 𝔼 g ∈ B with
        (fun j => label σ i f₀ j (g j)) = fun j => label σ i f₀ j (f j),
          (if pred g = walk o g (K + 1) then (1 : ℝ) else 0) ≤
        min (divergence (C f i') (f i₀ x)) 1 + κ *
            (∑ j with i + 1 < (j : Fin (K + 1)).val, cost j (C f j) +
              ∑ ℓ ∈ Ico (i + 1) K, ((K : ℝ) - ℓ) * c ℓ + 1) := fun f hf => by
      have hfC : f ∈ Fintype.piFinset (C f) := by rw [hbox]; simp [hf]
      have := ih (i + 1) (by omega) (C f) (hS f hf) f hfC
      rw [hbox] at this
      rwa [walk, dif_pos (by omega), walk_congr o i fun j hj => hF.known f hf f₀ h₀ j hj] at this
    refine (expect_le_expect step).trans ?_
    rw [expect_add_distrib, ← mul_expect, expect_add_distrib, expect_add_distrib,
      expect_const hBne, expect_const hBne, expect_sum_comm]
    -- the cost of one table
    have hcost : ∀ j : Fin (K + 1), i < (j : ℕ) →
        𝔼 f ∈ B, cost j (C f j) ≤ cost j (F j) + c i := fun j hj => by
      have h1 := expect_coordinate F hF.nonempty j
        fun h => cost j {h' ∈ F j | label σ i f₀ j h' = label σ i f₀ j h}
      have h2 : 𝔼 f ∈ B, cost j (C f j) =
          𝔼 h ∈ F j, cost j {h' ∈ F j | label σ i f₀ j h' = label σ i f₀ j h} := by
        rw [← h1]
        refine expect_congr (by convert hB) fun f _ => ?_
        rfl
      rw [h2]
      simp only [cost]
      rw [expect_add_distrib, expect_const (hF.nonempty j)]
      have h3 := expect_defect (hF.nonempty j) (label σ i f₀ j) (c := c i) (by
        refine le_trans (Real.log_le_log ?_ ?_) (card i)
        · exact_mod_cast card_pos.mpr ((hF.nonempty j).image _)
        · have : (F j).image (label σ i f₀ j) ⊆ (V i).image Sum.inr := fun v hv => by
            obtain ⟨h, _, rfl⟩ := mem_image.mp hv
            simp only [label, show ¬ (j : ℕ) ≤ i by omega, if_false]
            exact mem_image_of_mem _ (mem _ _ _ (Fin.pos_iff_ne_zero.mpr fun h0 => by
              subst h0; simp at hj))
          exact_mod_cast (card_le_card this).trans card_image_le)
      linarith
    -- the divergence at the next pointer
    have hdiv : 𝔼 f ∈ B, min (divergence (C f i') (f i₀ x)) 1 ≤
        min (divergence (F i₀) x) 1 + κ * 𝔼 f ∈ B, cost i' (C f i') := by
      have hne : i' ≠ i₀ := by simp [hi', hi₀, Fin.ext_iff]
      have h1 := expect_resample F i₀ fun f => min (divergence (C f i') (f i₀ x)) 1
      have h2 : 𝔼 f ∈ B, min (divergence (C f i') (f i₀ x)) 1 =
          𝔼 f ∈ B, 𝔼 h ∈ F i₀, min (divergence (C f i') (h x)) 1 := by
        refine Eq.trans ?_ (h1.symm.trans ?_)
        · exact expect_congr (by convert hB) fun _ _ => rfl
        · refine expect_congr (by convert hB.symm) fun f _ => expect_congr rfl fun h _ => ?_
          simp only [C, cell, Function.update_self, Function.update_of_ne hne]
      rw [h2, mul_expect, ← expect_const hBne (min (divergence (F i₀) x) 1), ← expect_add_distrib]
      refine expect_le_expect fun f hf => ?_
      have hne' := (hS f hf).nonempty i'
      refine (Entropy.expect_le (hF.nonempty i₀) x (fun y => min (divergence (C f i') y) 1)
        (fun y => le_min (divergence_nonneg hne' y) zero_le_one) fun y => min_le_right _ _).trans ?_
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hκ)
      exact sum_min_le_cost hne' e i' fun hj => by rw [hj]; exact (hS f hf).last
    have hsplit : ∀ g : Fin (K + 1) → ℝ, ∑ j with i < (j : Fin (K + 1)).val, g j =
        g i' + ∑ j with i + 1 < (j : Fin (K + 1)).val, g j := fun g => by
      have : (univ.filter fun j : Fin (K + 1) => i < j.val) =
          insert i' (univ.filter fun j : Fin (K + 1) => i + 1 < j.val) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert, hi', Fin.ext_iff]
        omega
      rw [this, sum_insert (by simp [hi'])]
    have hcard : ((#{j : Fin (K + 1) | i < j.val} : ℕ) : ℝ) ≤ (K : ℝ) - i := by
      have h1 : (univ.filter fun j : Fin (K + 1) => i < j.val) = Ioi i₀ := by
        ext j
        simp [hi₀, Fin.lt_def]
      rw [h1, Fin.card_Ioi, ← Nat.cast_sub (by omega)]
      exact_mod_cast (show K + 1 - 1 - i ≤ K - i by omega)
    have hsum : ∑ j with i < (j : Fin (K + 1)).val, 𝔼 f ∈ B, cost j (C f j) ≤
        ∑ j with i < (j : Fin (K + 1)).val, cost j (F j) + ((K : ℝ) - i) * c i := by
      refine (sum_le_sum fun j hj => hcost j (mem_filter.mp hj).2).trans ?_
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard (hc i))
    rw [hsplit fun j => 𝔼 f ∈ B, cost j (C f j)] at hsum
    rw [sum_eq_sum_Ico_succ_bot (show i < K by omega) fun ℓ => ((K : ℝ) - ℓ) * c ℓ]
    have hfin := mul_le_mul_of_nonneg_left hsum hκ
    linarith

open Classical in
/-- A predictor that sees one value of the last table and all summaries of the layers below `K`. -/
theorem success_le {V : ℕ → Finset Λ} {c : ℕ → ℝ} (hK : 0 < K)
    (dep : ∀ ℓ i f f', f i = f' i → (∀ ℓ' < ℓ, ∀ i' < i, σ ℓ' i' f = σ ℓ' i' f') →
      σ ℓ i f = σ ℓ i f')
    (mem : ∀ ℓ i f, 0 < i → σ ℓ i f ∈ V ℓ) (card : ∀ ℓ, Real.log #(V ℓ) ≤ c ℓ)
    (pred : Tables N K → ℕ)
    (hpred : ∀ f f', f (Fin.last K) e = f' (Fin.last K) e → (∀ ℓ < K, ∀ i, σ ℓ i f = σ ℓ i f') →
      pred f = pred f') :
    𝔼 f : Tables N K, (if pred f = walk o f (K + 1) then (1 : ℝ) else 0) ≤
      (Real.exp 1 - 1) / N * (∑ ℓ ∈ range K, ((K : ℝ) - ℓ) * c ℓ + 2) := by
  have hN : 0 < N := o.pos
  have hκ : 0 ≤ (Real.exp 1 - 1) / N := by
    have : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    positivity
  have hne : (univ : Finset (Fin N → Fin N)).Nonempty := ⟨fun _ => o, mem_univ _⟩
  have hTne : (univ : Finset (Tables N K)).Nonempty := ⟨fun _ _ => o, mem_univ _⟩
  let Q : Fin N → Finset (Fin N → Fin N) := fun y => univ.filter fun h => h e = y
  let C : Tables N K → Fin (K + 1) → Finset (Fin N → Fin N) := fun f j =>
    if j = Fin.last K then Q (f (Fin.last K) e) else univ
  have h0l : (0 : Fin (K + 1)) ≠ Fin.last K := by
    rw [Ne, Fin.ext_iff]
    simp
    omega
  have hlast : ∀ f, C f (Fin.last K) = Q (f (Fin.last K) e) := fun f => if_pos rfl
  have hbox : ∀ f, Fintype.piFinset (C f) =
      ({g | g (Fin.last K) e = f (Fin.last K) e} : Finset (Tables N K)) := fun f => by
    ext g
    simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      simpa [hlast, Q] using h (Fin.last K)
    · intro h j
      by_cases hj : j = Fin.last K
      · subst hj
        simpa [hlast, Q] using h
      · simp [C, hj]
  have hdiv : divergence (univ : Finset (Fin N → Fin N)) o ≤ 0 := by
    have h1 := sum_divergence_le hne
    rw [defect_univ] at h1
    exact (single_le_sum (fun x _ => divergence_nonneg hne x) (mem_univ o)).trans h1
  have step : ∀ f : Tables N K, 𝔼 g : Tables N K with g (Fin.last K) e = f (Fin.last K) e,
      (if pred g = walk o g (K + 1) then (1 : ℝ) else 0) ≤
        (Real.exp 1 - 1) / N * (defect (Q (f (Fin.last K) e)) +
          (1 - Real.log N) + ∑ ℓ ∈ range K, ((K : ℝ) - ℓ) * c ℓ + 1) := fun f => by
    have hf : f ∈ Fintype.piFinset (C f) := by rw [hbox]; simp
    have hS : Stage σ e 0 (C f) := by
      refine ⟨fun j => ⟨f j, Fintype.mem_piFinset.mp hf j⟩, fun _ _ _ _ _ h => by omega,
        fun _ _ _ _ _ h => by omega, ?_⟩
      rw [hlast]
      intro h hh h' hh'
      rw [(mem_filter.mp hh).2, (mem_filter.mp hh').2]
    have := potential o e dep mem card pred hpred K 0 (by omega) (C f) hS f hf
    rw [hbox] at this
    refine this.trans ?_
    have hC0 : C f ⟨0, by omega⟩ = univ := if_neg h0l
    have hd : min (divergence (C f ⟨0, by omega⟩) (walk o f 0)) 1 ≤ 0 := by
      rw [hC0]
      exact (min_le_left _ _).trans hdiv
    have hcost : ∑ j with 0 < (j : Fin (K + 1)).val, cost j (C f j) =
        defect (Q (f (Fin.last K) e)) + (1 - Real.log N) := by
      rw [sum_eq_single_of_mem (Fin.last K)
        (mem_filter.mpr ⟨mem_univ _, by rwa [Fin.val_last]⟩)]
      · rw [cost, if_pos rfl, hlast]
      · intro j _ hj
        simp [cost, C, hj, defect_univ]
    rw [hcost, range_eq_Ico]
    linarith
  rw [← expect_expect_fiber univ fun g : Tables N K => g (Fin.last K) e]
  refine (expect_le_expect fun f _ => step f).trans ?_
  rw [← mul_expect]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  rw [expect_add_distrib, expect_add_distrib, expect_add_distrib, expect_const hTne,
    expect_const hTne, expect_const hTne]
  have h1 := expect_coordinate (fun _ : Fin (K + 1) => (univ : Finset (Fin N → Fin N)))
    (fun _ => hne) (Fin.last K)
    fun h : Fin N → Fin N => defect (Q (h e))
  rw [Fintype.piFinset_univ] at h1
  have h2 := expect_defect hne (fun h : Fin N → Fin N => h e) (c := Real.log N) (by
    refine Real.log_le_log ?_ ?_
    · exact_mod_cast card_pos.mpr (hne.image _)
    · exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin N))
  rw [defect_univ] at h2
  rw [h1]
  linarith

end

end SSMComposition.Potential
