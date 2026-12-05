import EquiangularSeventh.CubicBound

/-!
# Radius-two tree tests

`push_quad`: for a relation `rel` on a finite type `P` (the oriented edges of a tree) and a map
`π : P → V` that sends `rel`-edges to edges of `G` and is injective on the neighbourhood of every
node
(a local covering), the push-forward `z w = √(∑_{π p = w} φ p ²)` has `z ⬝ z = φ ⬝ φ` and
`2 ∑_{rel a b} φ a φ b ≤ z ⬝ A z` (Cauchy-Schwarz on each fibre pair).

Applied to the non-backtracking trees of depth two from a vertex and from an edge, a Rayleigh bound
`y ⬝ A y ≤ 3 y ⬝ y` on the ball of radius two gives the vertex test `∑_{u ~ v} 1/(10 - d_u) ≤ 1` and
the
edge test `9 (1 - σ_u^v)(1 - σ_v^u) ≥ 1`; a strict Rayleigh bound gives the strict tests.
-/

namespace EquiangularSeventh.BallTests

open Finset Matrix

/-! ### Push-forward along a local covering -/

section Push

variable {P V : Type*} [Fintype P] [DecidableEq P] [Fintype V] [DecidableEq V]

/-- The push-forward `z w = √(∑_{π p = w} φ p ²)`. -/
noncomputable def push (π : P → V) (φ : P → ℝ) (w : V) : ℝ :=
  Real.sqrt (∑ p ∈ univ.filter (fun p => π p = w), φ p ^ 2)

omit [DecidableEq P] in
theorem push_dot (π : P → V) (φ : P → ℝ) : push π φ ⬝ᵥ push π φ = φ ⬝ᵥ φ := by
  classical
  have h : ∀ w, push π φ w * push π φ w = ∑ p ∈ univ.filter (fun p => π p = w), φ p ^ 2 :=
    fun w => Real.mul_self_sqrt (Finset.sum_nonneg fun p _ => sq_nonneg (φ p))
  simp only [dotProduct, h]
  rw [Finset.sum_fiberwise univ π (fun p => φ p ^ 2)]
  simp only [sq]

omit [DecidableEq P] [Fintype V] in
theorem push_support (π : P → V) (φ : P → ℝ) (w : V) (h : push π φ w ≠ 0) :
    ∃ p, π p = w ∧ φ p ≠ 0 := by
  classical
  by_contra hne
  simp only [not_exists, not_and, not_not] at hne
  apply h
  unfold push
  rw [Finset.sum_eq_zero fun p hp => by simp [hne p (mem_filter.1 hp).2], Real.sqrt_zero]

omit [Fintype P] [DecidableEq P] in
theorem sum_single_sq (s : Finset P) (c : P → Prop) [DecidablePred c] (f : P → ℝ)
    (h : ∀ b₁ ∈ s, ∀ b₂ ∈ s, c b₁ → c b₂ → b₁ = b₂) :
    (∑ b ∈ s, if c b then f b else 0) ^ 2 = ∑ b ∈ s, if c b then f b ^ 2 else 0 := by
  classical
  by_cases hex : ∃ b₀ ∈ s, c b₀
  · obtain ⟨b₀, hb₀, hc₀⟩ := hex
    have h0 : ∀ g : P → ℝ, ∑ b ∈ s, (if c b then g b else 0) = g b₀ := by
      intro g
      rw [Finset.sum_eq_single b₀ (fun b hb hne => if_neg fun hcb => hne (h b hb b₀ hb₀ hcb hc₀))
        (fun hn => absurd hb₀ hn), if_pos hc₀]
    rw [h0 f, h0 (fun b => f b ^ 2)]
  · simp only [not_exists, not_and] at hex
    rw [Finset.sum_eq_zero fun b hb => if_neg (hex b hb),
      Finset.sum_eq_zero fun b hb => if_neg (hex b hb)]
    ring

omit [Fintype P] [DecidableEq P] in
theorem sum_single_le (s : Finset P) (c : P → Prop) [DecidablePred c] (g : ℝ) (hg : 0 ≤ g)
    (h : ∀ b₁ ∈ s, ∀ b₂ ∈ s, c b₁ → c b₂ → b₁ = b₂) :
    ∑ b ∈ s, (if c b then g else 0) ≤ g := by
  classical
  by_cases hex : ∃ b₀ ∈ s, c b₀
  · obtain ⟨b₀, hb₀, hc₀⟩ := hex
    have e : ∑ b ∈ s, (if c b then g else 0) = g := by
      rw [Finset.sum_eq_single b₀ (fun b hb hne => if_neg fun hcb => hne (h b hb b₀ hb₀ hcb hc₀))
        (fun hn => absurd hb₀ hn), if_pos hc₀]
    exact e.le
  · simp only [not_exists, not_and] at hex
    rw [Finset.sum_eq_zero fun b hb => if_neg (hex b hb)]
    exact hg

omit [DecidableEq P] in
/-- **Push-forward along a local covering.** -/
theorem push_quad (G : SimpleGraph V) [DecidableRel G.Adj] (rel : P → P → Prop)
    [DecidableRel rel] (π : P → V) (hcov : ∀ a b, rel a b → G.Adj (π a) (π b))
    (hanti : ∀ a b, rel a b → ¬ rel b a)
    (hinj : ∀ a b₁ b₂, (rel a b₁ ∨ rel b₁ a) → (rel a b₂ ∨ rel b₂ a) → π b₁ = π b₂ → b₁ = b₂)
    (φ : P → ℝ) :
    2 * ∑ a, ∑ b, (if rel a b then φ a * φ b else 0) ≤
      push π φ ⬝ᵥ (G.adjMatrix ℝ *ᵥ push π φ) := by
  classical
  have h1 : 2 * ∑ a, ∑ b, (if rel a b then φ a * φ b else 0) ≤
      ∑ a, ∑ b, (if (rel a b ∨ rel b a) then |φ a| * |φ b| else 0) := by
    have hsw : ∑ a, ∑ b, (if rel a b then φ a * φ b else 0) =
        ∑ a, ∑ b, (if rel b a then φ a * φ b else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [mul_comm]
    rw [two_mul]
    nth_rewrite 2 [hsw]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    have hab : |φ a * φ b| = |φ a| * |φ b| := abs_mul _ _
    by_cases h1 : rel a b
    · have h2 : ¬ rel b a := hanti a b h1
      rw [if_pos h1, if_neg h2, if_pos (Or.inl h1), add_zero, ← hab]
      exact le_abs_self _
    · by_cases h2 : rel b a
      · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2), zero_add, ← hab]
        exact le_abs_self _
      · have h3 : ¬ (rel a b ∨ rel b a) := fun h => h.elim h1 h2
        rw [if_neg h1, if_neg h2, if_neg h3, add_zero]
  have h2 : ∑ a, ∑ b, (if (rel a b ∨ rel b a) then |φ a| * |φ b| else 0) =
      ∑ w, ∑ w', ∑ a ∈ univ.filter (fun a => π a = w), ∑ b ∈ univ.filter (fun b => π b = w'),
        (if (rel a b ∨ rel b a) then |φ a| * |φ b| else 0) := by
    rw [← Finset.sum_fiberwise univ π]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact (Finset.sum_congr rfl fun a _ => (Finset.sum_fiberwise univ π _).symm).trans
      Finset.sum_comm
  have h3 : ∀ w w', ∑ a ∈ univ.filter (fun a => π a = w), ∑ b ∈ univ.filter (fun b => π b = w'),
      (if (rel a b ∨ rel b a) then |φ a| * |φ b| else 0) ≤
        (if G.Adj w w' then push π φ w * push π φ w' else 0) := by
    intro w w'
    by_cases hadj : G.Adj w w'
    · rw [if_pos hadj]
      have e1 : ∀ a, ∑ b ∈ univ.filter (fun b => π b = w'),
          (if (rel a b ∨ rel b a) then |φ a| * |φ b| else 0) =
            |φ a| * ∑ b ∈ univ.filter (fun b => π b = w'),
              (if (rel a b ∨ rel b a) then |φ b| else 0) := by
        intro a
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun a _ => e1 a]
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
      have hA : ∑ a ∈ univ.filter (fun a => π a = w), |φ a| ^ 2 =
          ∑ a ∈ univ.filter (fun a => π a = w), φ a ^ 2 :=
        Finset.sum_congr rfl fun a _ => sq_abs _
      rw [hA]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply Real.sqrt_le_sqrt
      calc ∑ a ∈ univ.filter (fun a => π a = w),
            (∑ b ∈ univ.filter (fun b => π b = w'), if (rel a b ∨ rel b a) then |φ b| else 0) ^ 2
          = ∑ a ∈ univ.filter (fun a => π a = w), ∑ b ∈ univ.filter (fun b => π b = w'),
              (if (rel a b ∨ rel b a) then |φ b| ^ 2 else 0) := by
            refine Finset.sum_congr rfl fun a _ => sum_single_sq _ _ _ ?_
            intro b₁ hb₁ b₂ hb₂ hc₁ hc₂
            exact hinj a b₁ b₂ hc₁ hc₂ (by rw [(mem_filter.1 hb₁).2, (mem_filter.1 hb₂).2])
        _ = ∑ b ∈ univ.filter (fun b => π b = w'), ∑ a ∈ univ.filter (fun a => π a = w),
              (if (rel a b ∨ rel b a) then φ b ^ 2 else 0) := by
            rw [Finset.sum_comm]
            simp only [sq_abs]
        _ ≤ ∑ b ∈ univ.filter (fun b => π b = w'), φ b ^ 2 := by
            refine Finset.sum_le_sum fun b _ => sum_single_le _ _ _ (sq_nonneg _) ?_
            intro a₁ ha₁ a₂ ha₂ hc₁ hc₂
            exact hinj b a₁ a₂ hc₁.symm hc₂.symm
              (by rw [(mem_filter.1 ha₁).2, (mem_filter.1 ha₂).2])
    · rw [if_neg hadj]
      apply le_of_eq
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => if_neg ?_
      intro hE
      apply hadj
      rw [← (mem_filter.1 ha).2, ← (mem_filter.1 hb).2]
      rcases hE with h | h
      · exact hcov a b h
      · exact (hcov b a h).symm
  have h4 : push π φ ⬝ᵥ (G.adjMatrix ℝ *ᵥ push π φ) =
      ∑ w, ∑ w', (if G.Adj w w' then push π φ w * push π φ w' else 0) := by
    simp only [dotProduct, mulVec, SimpleGraph.adjMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
    split_ifs <;> ring
  calc 2 * ∑ a, ∑ b, (if rel a b then φ a * φ b else 0)
      ≤ _ := h1
    _ = _ := h2
    _ ≤ ∑ w, ∑ w', (if G.Adj w w' then push π φ w * push π φ w' else 0) :=
        Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun w' _ => h3 w w'
    _ = _ := h4.symm

end Push

/-! ### The half-tree of depth two -/

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The ball of radius two around `v`. -/
def InBall2 (v u : V) : Prop :=
  u = v ∨ G.Adj v u ∨ ∃ w, G.Adj v w ∧ G.Adj w u

/-- Nodes of a half-tree: the root, a child `x`, a grandchild `(x, y)`. -/
abbrev Node (V : Type*) := Option (V ⊕ V × V)

/-- Oriented edges of the half-tree at the root `r`, children restricted by `ok`. -/
def hrel (r : V) (ok : V → Prop) : Node V → Node V → Prop
  | none, some (Sum.inl x) => G.Adj r x ∧ ok x
  | some (Sum.inl x), some (Sum.inr (x', y)) =>
      x = x' ∧ (G.Adj r x ∧ ok x) ∧ G.Adj x y ∧ y ≠ r
  | _, _ => False

/-- The projection of a half-tree to `V`. -/
def hproj (r : V) : Node V → V
  | none => r
  | some (Sum.inl x) => x
  | some (Sum.inr (_, y)) => y

/-- The half-tree relation, decided classically. -/
noncomputable instance (r : V) (ok : V → Prop) : DecidableRel (hrel G r ok) :=
  fun _ _ => Classical.propDecidable _

/-- `3 / (10 - d_x)`. -/
noncomputable def aa (x : V) : ℝ := 3 / (10 - (G.degree x : ℝ))

open Classical in
/-- The test vector on the half-tree: `p` at the root, `aa x p` at a child, `aa x p / 3` below. -/
noncomputable def hphi (r : V) (ok : V → Prop) (p : ℝ) : Node V → ℝ
  | none => p
  | some (Sum.inl x) => if G.Adj r x ∧ ok x then aa G x * p else 0
  | some (Sum.inr (x, y)) => if (G.Adj r x ∧ ok x) ∧ G.Adj x y ∧ y ≠ r then aa G x * p / 3 else 0

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem hrel_cov (r : V) (ok : V → Prop) :
    ∀ a b, hrel G r ok a b → G.Adj (hproj r a) (hproj r b) := by
  classical
  classical
  rintro (_ | (x | ⟨x, y⟩)) (_ | (x' | ⟨x', y'⟩)) h <;> simp only [hrel, hproj] at h ⊢
  · exact h.1
  · exact h.2.2.1

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem hrel_anti (r : V) (ok : V → Prop) : ∀ a b, hrel G r ok a b → ¬ hrel G r ok b a := by
  classical
  classical
  rintro (_ | (x | ⟨x, y⟩)) (_ | (x' | ⟨x', y'⟩)) h <;> simp only [hrel] at h ⊢ <;> simp

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem hrel_inj (r : V) (ok : V → Prop) :
    ∀ a b₁ b₂, (hrel G r ok a b₁ ∨ hrel G r ok b₁ a) → (hrel G r ok a b₂ ∨ hrel G r ok b₂ a) →
      hproj r b₁ = hproj r b₂ → b₁ = b₂ := by
  classical
  classical
  rintro (_ | (x | ⟨x, y⟩)) (_ | (x₁ | ⟨x₁, y₁⟩)) (_ | (x₂ | ⟨x₂, y₂⟩)) h1 h2 h3 <;>
    simp_all [hrel, hproj]

open Classical in
theorem hrel_sum (r : V) (ok : V → Prop) (φ : Node V → ℝ) :
    ∑ a, ∑ b, (if hrel G r ok a b then φ a * φ b else 0) =
      ∑ x, (if G.Adj r x ∧ ok x then φ none * φ (some (Sum.inl x)) else 0) +
        ∑ x, ∑ y, (if (G.Adj r x ∧ ok x) ∧ G.Adj x y ∧ y ≠ r then
          φ (some (Sum.inl x)) * φ (some (Sum.inr (x, y))) else 0) := by
  rw [Finset.sum_comm]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, hrel, ↓reduceIte,
    Finset.sum_const_zero, add_zero, zero_add]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : G.Adj r x ∧ ok x <;> simp [h]
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
    by_cases h : (G.Adj r x ∧ ok x) ∧ G.Adj x y ∧ y ≠ r <;> simp [h]

omit [DecidableEq V] in
theorem hnorm_sum (φ : Node V → ℝ) :
    ∑ a, φ a ^ 2 = φ none ^ 2 + ∑ x, φ (some (Sum.inl x)) ^ 2 +
      ∑ x, ∑ y, φ (some (Sum.inr (x, y))) ^ 2 := by
  classical
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  ring

omit [DecidableEq V] in
theorem aa_id (x : V) : aa G x ^ 2 * ((G.degree x : ℝ) - 10) = -3 * aa G x := by
  classical
  unfold aa
  by_cases h : (10 : ℝ) - G.degree x = 0
  · rw [h, div_zero]
    ring
  · field_simp
    ring

theorem filter_erase (x r : V) :
    (univ.filter (fun y => G.Adj x y ∧ y ≠ r)) = (G.neighborFinset x).erase r := by
  ext y
  simp [and_comm]

open Classical in
/-- One child `x` of the half-tree: its contribution to `2 (edge sum) - 3 (norm)`. -/
theorem half_term (r : V) (ok : V → Prop) (p : ℝ) (x : V) :
    2 * (if G.Adj r x ∧ ok x then hphi G r ok p none * hphi G r ok p (some (Sum.inl x)) else 0) +
      2 * ∑ y, (if (G.Adj r x ∧ ok x) ∧ G.Adj x y ∧ y ≠ r then
        hphi G r ok p (some (Sum.inl x)) * hphi G r ok p (some (Sum.inr (x, y))) else 0) -
      3 * hphi G r ok p (some (Sum.inl x)) ^ 2 -
      3 * ∑ y, hphi G r ok p (some (Sum.inr (x, y))) ^ 2 =
    p ^ 2 * (if G.Adj r x ∧ ok x then aa G x else 0) := by
  by_cases hA : G.Adj r x ∧ ok x
  · have e1 : ∀ y, (if (G.Adj r x ∧ ok x) ∧ G.Adj x y ∧ y ≠ r then
        hphi G r ok p (some (Sum.inl x)) * hphi G r ok p (some (Sum.inr (x, y))) else 0) =
          (if G.Adj x y ∧ y ≠ r then aa G x * p * (aa G x * p / 3) else 0) := by
      intro y
      by_cases hC : G.Adj x y ∧ y ≠ r
      · rw [if_pos ⟨hA, hC⟩, if_pos hC]
        simp only [hphi, if_pos hA, if_pos (And.intro hA hC)]
      · rw [if_neg (fun h => hC h.2), if_neg hC]
    have e2 : ∀ y, hphi G r ok p (some (Sum.inr (x, y))) ^ 2 =
        (if G.Adj x y ∧ y ≠ r then (aa G x * p / 3) ^ 2 else 0) := by
      intro y
      by_cases hC : G.Adj x y ∧ y ≠ r
      · rw [if_pos hC]
        simp only [hphi, if_pos (And.intro hA hC)]
      · rw [if_neg hC]
        simp only [hphi, if_neg (fun h : (G.Adj r x ∧ ok x) ∧ G.Adj x y ∧ y ≠ r => hC h.2)]
        ring
    rw [Finset.sum_congr rfl fun y _ => e1 y, Finset.sum_congr rfl fun y _ => e2 y,
      ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
      nsmul_eq_mul, filter_erase]
    have hr : r ∈ G.neighborFinset x := (G.mem_neighborFinset x r).2 hA.1.symm
    have hd1 : 1 ≤ G.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.2 ⟨r, hr⟩
    rw [Finset.card_erase_of_mem hr, SimpleGraph.card_neighborFinset_eq_degree,
      Nat.cast_sub hd1, Nat.cast_one]
    simp only [hphi, if_pos hA]
    linear_combination (p ^ 2 / 3) * aa_id G x
  · have e1 : ∀ y, (if (G.Adj r x ∧ ok x) ∧ G.Adj x y ∧ y ≠ r then
        hphi G r ok p (some (Sum.inl x)) * hphi G r ok p (some (Sum.inr (x, y))) else 0) = 0 :=
      fun y => if_neg fun h => hA h.1
    have e2 : ∀ y, hphi G r ok p (some (Sum.inr (x, y))) ^ 2 = 0 := by
      intro y
      simp only [hphi, if_neg (fun h : (G.Adj r x ∧ ok x) ∧ G.Adj x y ∧ y ≠ r => hA h.1)]
      ring
    rw [Finset.sum_congr rfl fun y _ => e1 y, Finset.sum_congr rfl fun y _ => e2 y, if_neg hA,
      if_neg hA]
    simp only [hphi, if_neg hA]
    simp

omit [DecidableEq V] in
theorem combine (f1 f3 : V → ℝ) (f2 f4 : V → V → ℝ) (c : ℝ) :
    2 * (∑ x, f1 x + ∑ x, ∑ y, f2 x y) - 3 * (c + ∑ x, f3 x + ∑ x, ∑ y, f4 x y) =
      ∑ x, (2 * f1 x + 2 * ∑ y, f2 x y - 3 * f3 x - 3 * ∑ y, f4 x y) - 3 * c := by
  classical
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

open Classical in
/-- **The half-tree identity:** `2 (edge sum) - 3 (norm) = p² (∑_{x valid} aa x - 3)`. -/
theorem half_diff (r : V) (ok : V → Prop) (p : ℝ) :
    2 * ∑ a, ∑ b, (if hrel G r ok a b then hphi G r ok p a * hphi G r ok p b else 0) -
      3 * ∑ a, hphi G r ok p a ^ 2 =
    p ^ 2 * (∑ x, (if G.Adj r x ∧ ok x then aa G x else 0) - 3) := by
  rw [hrel_sum, hnorm_sum, combine, Finset.sum_congr rfl fun x _ => half_term G r ok p x,
    ← Finset.mul_sum]
  simp only [hphi]
  ring

theorem dot_eq_sum_sq {P : Type*} [Fintype P] (φ : P → ℝ) : φ ⬝ᵥ φ = ∑ a, φ a ^ 2 := by
  simp only [dotProduct, sq]

omit [DecidableEq V] in
theorem sum_aa (v : V) (inst : ∀ x, Decidable (G.Adj v x)) :
    ∑ x, @ite _ (G.Adj v x) (inst x) (aa G x) 0 =
      3 * ∑ u ∈ G.neighborFinset v, (1 : ℝ) / (10 - G.degree u) := by
  classical
  have e : ∑ x, @ite _ (G.Adj v x) (inst x) (aa G x) 0 = ∑ x ∈ G.neighborFinset v, aa G x := by
    rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : G.Adj v x <;> simp [h]
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold aa
  ring

/-- The vertex test vector is supported on the ball of radius two. -/
theorem vertex_support (v : V) (w : V)
    (hw : push (hproj v) (hphi G v (fun _ => True) 1) w ≠ 0) : InBall2 G v w := by
  obtain ⟨a, ha, hφa⟩ := push_support _ _ w hw
  rcases a with _ | (x | ⟨x, y⟩)
  · exact Or.inl ha.symm
  · simp only [hproj] at ha
    have hx : G.Adj v x := by
      by_contra hn
      apply hφa
      simp only [hphi]
      rw [if_neg (fun h => hn h.1)]
    exact Or.inr (Or.inl (ha ▸ hx))
  · simp only [hproj] at ha
    have hxy : G.Adj v x ∧ G.Adj x y := by
      by_contra hn
      apply hφa
      simp only [hphi]
      rw [if_neg (fun h => hn ⟨h.1.1, h.2.1⟩)]
    exact Or.inr (Or.inr ⟨x, hxy.1, ha ▸ hxy.2⟩)

theorem vertex_norm_pos (v : V) :
    0 < push (hproj v) (hphi G v (fun _ => True) 1) ⬝ᵥ
      push (hproj v) (hphi G v (fun _ => True) 1) := by
  rw [push_dot, dot_eq_sum_sq, hnorm_sum]
  have h1 : hphi G v (fun _ => True) 1 none = 1 := rfl
  rw [h1]
  have h2 := Finset.sum_nonneg fun x (_ : x ∈ (univ : Finset V)) =>
    sq_nonneg (hphi G v (fun _ => True) 1 (some (Sum.inl x)))
  have h3 := Finset.sum_nonneg fun x (_ : x ∈ (univ : Finset V)) =>
    Finset.sum_nonneg fun y (_ : y ∈ (univ : Finset V)) =>
      sq_nonneg (hphi G v (fun _ => True) 1 (some (Sum.inr (x, y))))
  linarith

/-- The Rayleigh quotient of the push-forward of the vertex test vector. -/
theorem vertex_gap (v : V) :
    3 * (∑ u ∈ G.neighborFinset v, (1 : ℝ) / (10 - G.degree u) - 1) ≤
      push (hproj v) (hphi G v (fun _ => True) 1) ⬝ᵥ
          (G.adjMatrix ℝ *ᵥ push (hproj v) (hphi G v (fun _ => True) 1)) -
        3 * (push (hproj v) (hphi G v (fun _ => True) 1) ⬝ᵥ
          push (hproj v) (hphi G v (fun _ => True) 1)) := by
  have hq := push_quad G (hrel G v (fun _ => True)) (hproj v) (hrel_cov G v _) (hrel_anti G v _)
    (hrel_inj G v _) (hphi G v (fun _ => True) 1)
  have hdiff := half_diff G v (fun _ => True) 1
  rw [push_dot, dot_eq_sum_sq]
  simp only [and_true] at hdiff
  rw [sum_aa] at hdiff
  linarith

omit [DecidableEq V] in
/-- **Vertex test.** `λ₁(B₂(v)) ≤ 3` in Rayleigh form gives `∑_{u ~ v} 1/(10 - d_u) ≤ 1`. -/
theorem vertex_test (v : V)
    (hball : ∀ y : V → ℝ, (∀ w, y w ≠ 0 → InBall2 G v w) →
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 3 * (y ⬝ᵥ y)) :
    ∑ u ∈ G.neighborFinset v, (1 : ℝ) / (10 - G.degree u) ≤ 1 := by
  classical
  have h1 := hball _ (vertex_support G v)
  have h2 := vertex_gap G v
  linarith

omit [DecidableEq V] in
/-- **Strict vertex test.** `λ₁(B₂(v)) < 3` in Rayleigh form gives `∑_{u ~ v} 1/(10 - d_u) < 1`. -/
theorem vertex_test_strict (v : V)
    (hball : ∀ y : V → ℝ, y ≠ 0 → (∀ w, y w ≠ 0 → InBall2 G v w) →
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) < 3 * (y ⬝ᵥ y)) :
    ∑ u ∈ G.neighborFinset v, (1 : ℝ) / (10 - G.degree u) < 1 := by
  classical
  have hne : push (hproj v) (hphi G v (fun _ => True) 1) ≠ 0 := by
    intro h
    have := vertex_norm_pos G v
    rw [h, dotProduct_zero] at this
    exact lt_irrefl _ this
  have h1 := hball _ hne (vertex_support G v)
  have h2 := vertex_gap G v
  linarith

omit [DecidableEq V] in
theorem sum_adj_const (r : V) (c : ℝ) (inst : ∀ x, Decidable (G.Adj r x)) :
    ∑ x, @ite _ (G.Adj r x) (inst x) c 0 = G.degree r * c := by
  classical
  have e : ∑ x, @ite _ (G.Adj r x) (inst x) c 0 = ∑ x ∈ G.neighborFinset r, c := by
    rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : G.Adj r x <;> simp [h]
  rw [e, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]

/-- The star test vector: `3` at the root, `1` at each neighbour. -/
noncomputable def sphi (r : V) : Node V → ℝ
  | none => 3
  | some (Sum.inl x) => if G.Adj r x then 1 else 0
  | some (Sum.inr _) => 0

theorem star_gap (r : V) :
    3 * (G.degree r : ℝ) - 27 ≤
      push (hproj r) (sphi G r) ⬝ᵥ (G.adjMatrix ℝ *ᵥ push (hproj r) (sphi G r)) -
        3 * (push (hproj r) (sphi G r) ⬝ᵥ push (hproj r) (sphi G r)) := by
  have hq := push_quad G (hrel G r (fun _ => True)) (hproj r) (hrel_cov G r _) (hrel_anti G r _)
    (hrel_inj G r _) (sphi G r)
  have hs := hrel_sum G r (fun _ => True) (sphi G r)
  simp only [and_true] at hs
  have e1 : ∀ x, (if G.Adj r x then sphi G r none * sphi G r (some (Sum.inl x)) else 0) =
      (if G.Adj r x then (3 : ℝ) else 0) := by
    intro x
    by_cases h : G.Adj r x <;> simp [h, sphi]
  have e2 : ∀ x y, (if G.Adj r x ∧ G.Adj x y ∧ y ≠ r then
      sphi G r (some (Sum.inl x)) * sphi G r (some (Sum.inr (x, y))) else 0) = 0 := by
    intro x y
    simp [sphi]
  rw [Finset.sum_congr rfl fun x _ => e1 x,
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => e2 x y, sum_adj_const] at hs
  simp only [Finset.sum_const_zero, add_zero] at hs
  have hn := hnorm_sum (sphi G r)
  have e3 : ∀ x, sphi G r (some (Sum.inl x)) ^ 2 = (if G.Adj r x then (1 : ℝ) else 0) := by
    intro x
    by_cases h : G.Adj r x <;> simp [h, sphi]
  have e4 : ∀ x y, sphi G r (some (Sum.inr (x, y))) ^ 2 = 0 := by
    intro x y
    simp [sphi]
  rw [Finset.sum_congr rfl fun x _ => e3 x,
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => e4 x y, sum_adj_const] at hn
  simp only [Finset.sum_const_zero, add_zero] at hn
  have h0 : sphi G r none = 3 := rfl
  rw [push_dot, dot_eq_sum_sq, hn, h0]
  rw [hs] at hq
  nlinarith [hq]

theorem star_support (r w : V) (hw : push (hproj r) (sphi G r) w ≠ 0) : w = r ∨ G.Adj r w := by
  obtain ⟨a, ha, hφa⟩ := push_support _ _ w hw
  rcases a with _ | (x | ⟨x, y⟩)
  · exact Or.inl ha.symm
  · simp only [hproj] at ha
    have hx : G.Adj r x := by
      by_contra hn
      apply hφa
      simp [sphi, hn]
    exact Or.inr (ha ▸ hx)
  · exact absurd rfl hφa

omit [DecidableEq V] in
/-- **Star test.** `λ₁ ≤ 3` on the closed neighbourhood of `r` (Rayleigh form) gives `deg r ≤ 9`. -/
theorem star_test (r : V)
    (hball : ∀ y : V → ℝ, (∀ w, y w ≠ 0 → w = r ∨ G.Adj r w) →
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 3 * (y ⬝ᵥ y)) : G.degree r ≤ 9 := by
  classical
  have h1 := hball _ (star_support G r)
  have h2 := star_gap G r
  have h3 : (G.degree r : ℝ) ≤ 9 := by linarith
  exact_mod_cast h3

omit [DecidableEq V] in
/-- **Strict star test.** `deg r ≤ 8`. -/
theorem star_test_strict (r : V)
    (hball : ∀ y : V → ℝ, y ≠ 0 → (∀ w, y w ≠ 0 → w = r ∨ G.Adj r w) →
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) < 3 * (y ⬝ᵥ y)) : G.degree r ≤ 8 := by
  classical
  have hne : push (hproj r) (sphi G r) ≠ 0 := by
    intro h
    have hpos : 0 < push (hproj r) (sphi G r) ⬝ᵥ push (hproj r) (sphi G r) := by
      rw [push_dot, dot_eq_sum_sq, hnorm_sum]
      have h0 : sphi G r none = 3 := rfl
      rw [h0]
      have h2 := Finset.sum_nonneg fun x (_ : x ∈ (univ : Finset V)) =>
        sq_nonneg (sphi G r (some (Sum.inl x)))
      have h3 := Finset.sum_nonneg fun x (_ : x ∈ (univ : Finset V)) =>
        Finset.sum_nonneg fun y (_ : y ∈ (univ : Finset V)) =>
          sq_nonneg (sphi G r (some (Sum.inr (x, y))))
      linarith
    rw [h, dotProduct_zero] at hpos
    exact lt_irrefl _ hpos
  have h1 := hball _ hne (star_support G r)
  have h2 := star_gap G r
  have h3 : (G.degree r : ℝ) < 9 := by linarith
  have h4 : G.degree r < 9 := by exact_mod_cast h3
  omega

/-! ### The edge tree: two half-trees joined at the root edge -/

/-- Oriented edges of the tree of depth two from the edge `uv`. -/
def erel (u v : V) : Bool × Node V → Bool × Node V → Prop
  | (true, a), (true, b) => hrel G u (fun x => x ≠ v) a b
  | (false, a), (false, b) => hrel G v (fun x => x ≠ u) a b
  | (true, none), (false, none) => True
  | _, _ => False

/-- The projection of the edge tree. -/
def eproj (u v : V) : Bool × Node V → V
  | (true, a) => hproj u a
  | (false, a) => hproj v a

/-- The edge test vector with root values `p` at `u` and `q` at `v`. -/
noncomputable def ephi (u v : V) (p q : ℝ) : Bool × Node V → ℝ
  | (true, a) => hphi G u (fun x => x ≠ v) p a
  | (false, a) => hphi G v (fun x => x ≠ u) q a

/-- The edge-tree relation, decided classically. -/
noncomputable instance (u v : V) : DecidableRel (erel G u v) :=
  fun _ _ => Classical.propDecidable _

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem erel_cov (u v : V) (huv : G.Adj u v) :
    ∀ A B, erel G u v A B → G.Adj (eproj u v A) (eproj u v B) := by
  classical
  classical
  rintro ⟨_ | _, a⟩ ⟨_ | _, b⟩ h
  · exact hrel_cov G v _ a b h
  · simp only [erel] at h
  · rcases a with _ | a <;> rcases b with _ | b <;> simp only [erel] at h
    exact huv
  · exact hrel_cov G u _ a b h

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem erel_anti (u v : V) : ∀ A B, erel G u v A B → ¬ erel G u v B A := by
  classical
  classical
  rintro ⟨_ | _, a⟩ ⟨_ | _, b⟩ h
  · exact hrel_anti G v _ a b h
  · simp only [erel] at h
  · simp only [erel]
    exact id
  · exact hrel_anti G u _ a b h

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem erel_inj (u v : V) :
    ∀ A B₁ B₂, (erel G u v A B₁ ∨ erel G u v B₁ A) → (erel G u v A B₂ ∨ erel G u v B₂ A) →
      eproj u v B₁ = eproj u v B₂ → B₁ = B₂ := by
  classical
  classical
  rintro ⟨_ | _, a⟩ ⟨_ | _, b₁⟩ ⟨_ | _, b₂⟩ h1 h2 h3
  · exact congrArg _ (hrel_inj G v _ a b₁ b₂ h1 h2 h3)
  · rcases a with _ | (x | ⟨x, y⟩) <;> rcases b₁ with _ | (x₁ | ⟨x₁, y₁⟩) <;>
      rcases b₂ with _ | (x₂ | ⟨x₂, y₂⟩) <;> simp_all [erel, eproj, hrel, hproj]
  · rcases a with _ | (x | ⟨x, y⟩) <;> rcases b₁ with _ | (x₁ | ⟨x₁, y₁⟩) <;>
      rcases b₂ with _ | (x₂ | ⟨x₂, y₂⟩) <;> simp_all [erel, eproj, hrel, hproj]
  · rcases a with _ | (x | ⟨x, y⟩) <;> rcases b₁ with _ | (x₁ | ⟨x₁, y₁⟩) <;>
      rcases b₂ with _ | (x₂ | ⟨x₂, y₂⟩) <;> simp_all [erel, eproj, hproj]
  · rcases a with _ | (x | ⟨x, y⟩) <;> rcases b₁ with _ | (x₁ | ⟨x₁, y₁⟩) <;>
      rcases b₂ with _ | (x₂ | ⟨x₂, y₂⟩) <;> simp_all [erel, eproj, hproj]
  · rcases a with _ | (x | ⟨x, y⟩) <;> rcases b₁ with _ | (x₁ | ⟨x₁, y₁⟩) <;>
      rcases b₂ with _ | (x₂ | ⟨x₂, y₂⟩) <;> simp_all [erel, eproj, hrel, hproj]
  · rcases a with _ | (x | ⟨x, y⟩) <;> rcases b₁ with _ | (x₁ | ⟨x₁, y₁⟩) <;>
      rcases b₂ with _ | (x₂ | ⟨x₂, y₂⟩) <;> simp_all [erel, eproj, hrel, hproj]
  · exact congrArg _ (hrel_inj G u _ a b₁ b₂ h1 h2 h3)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem erel_sum (u v : V) (φ : Bool × Node V → ℝ) :
    ∑ A, ∑ B, (if erel G u v A B then φ A * φ B else 0) =
      ∑ a, ∑ b, (if hrel G u (fun x => x ≠ v) a b then φ (true, a) * φ (true, b) else 0) +
        ∑ a, ∑ b, (if hrel G v (fun x => x ≠ u) a b then φ (false, a) * φ (false, b) else 0) +
          φ (true, none) * φ (false, none) := by
  classical
  have c1 : ∑ a, ∑ b, (if erel G u v (true, a) (false, b) then φ (true, a) * φ (false, b) else 0) =
      φ (true, none) * φ (false, none) := by
    simp only [Fintype.sum_option, erel, ↓reduceIte, Finset.sum_const_zero, add_zero]
  have c2 : ∑ a, ∑ b, (if erel G u v (false, a) (true, b) then φ (false, a) * φ (true, b) else 0) =
      0 := by
    simp only [erel, ↓reduceIte, Finset.sum_const_zero]
  have s1 : ∑ a, ∑ b, (if erel G u v (true, a) (true, b) then φ (true, a) * φ (true, b) else 0) =
      ∑ a, ∑ b, (if hrel G u (fun x => x ≠ v) a b then φ (true, a) * φ (true, b) else 0) := rfl
  have s2 :
      ∑ a, ∑ b, (if erel G u v (false, a) (false, b) then φ (false, a) * φ (false, b) else 0) =
      ∑ a, ∑ b, (if hrel G v (fun x => x ≠ u) a b then φ (false, a) * φ (false, b) else 0) := rfl
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  rw [c1, c2, s1, s2]
  ring

omit [DecidableEq V] in
theorem enorm_sum (φ : Bool × Node V → ℝ) :
    ∑ A, φ A ^ 2 = ∑ a, φ (true, a) ^ 2 + ∑ a, φ (false, a) ^ 2 := by
  classical
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]

theorem sum_aa_erase (u v : V) (inst : ∀ x, Decidable (G.Adj u x ∧ x ≠ v)) :
    ∑ x, @ite _ (G.Adj u x ∧ x ≠ v) (inst x) (aa G x) 0 =
      3 * ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x) := by
  have e : ∑ x, @ite _ (G.Adj u x ∧ x ≠ v) (inst x) (aa G x) 0 =
      ∑ x ∈ (G.neighborFinset u).erase v, aa G x := by
    have hf : (G.neighborFinset u).erase v = univ.filter (fun x => G.Adj u x ∧ x ≠ v) := by
      ext x
      simp [and_comm]
    rw [hf, Finset.sum_filter]
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold aa
  ring

theorem half_support (r : V) (ok : V → Prop) (p : ℝ) (a : Node V) (h : hphi G r ok p a ≠ 0) :
    InBall2 G r (hproj r a) := by
  rcases a with _ | (x | ⟨x, y⟩)
  · exact Or.inl rfl
  · have hx : G.Adj r x := by
      by_contra hn
      apply h
      simp only [hphi]
      rw [if_neg (fun h' => hn h'.1)]
    exact Or.inr (Or.inl hx)
  · have hxy : G.Adj r x ∧ G.Adj x y := by
      by_contra hn
      apply h
      simp only [hphi]
      rw [if_neg (fun h' => hn ⟨h'.1.1, h'.2.1⟩)]
    exact Or.inr (Or.inr ⟨x, hxy.1, hxy.2⟩)

theorem edge_support (u v : V) (p q : ℝ) (w : V) (hw : push (eproj u v) (ephi G u v p q) w ≠ 0) :
    InBall2 G u w ∨ InBall2 G v w := by
  obtain ⟨⟨_ | _, a⟩, ha, hφa⟩ := push_support _ _ w hw
  · right
    rw [← ha]
    exact half_support G v _ q a hφa
  · left
    rw [← ha]
    exact half_support G u _ p a hφa

/-- `2 (edge sum) - 3 (norm) = 2 p q - 3 t_u p² - 3 t_v q²` for the edge test vector. -/
theorem edge_gap (u v : V) (huv : G.Adj u v) (p q : ℝ) :
    2 * p * q + p ^ 2 * (3 * ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x) - 3) +
        q ^ 2 * (3 * ∑ x ∈ (G.neighborFinset v).erase u, (1 : ℝ) / (10 - G.degree x) - 3) ≤
      push (eproj u v) (ephi G u v p q) ⬝ᵥ (G.adjMatrix ℝ *ᵥ push (eproj u v) (ephi G u v p q)) -
        3 * (push (eproj u v) (ephi G u v p q) ⬝ᵥ push (eproj u v) (ephi G u v p q)) := by
  have hq := push_quad G (erel G u v) (eproj u v) (erel_cov G u v huv) (erel_anti G u v)
    (erel_inj G u v) (ephi G u v p q)
  have hu := half_diff G u (fun x => x ≠ v) p
  have hv := half_diff G v (fun x => x ≠ u) q
  beta_reduce at hu hv
  erw [sum_aa_erase G u v] at hu
  erw [sum_aa_erase G v u] at hv
  have hs := erel_sum G u v (ephi G u v p q)
  have hn := enorm_sum (ephi G u v p q)
  have e1 : ephi G u v p q (true, none) = p := rfl
  have e2 : ephi G u v p q (false, none) = q := rfl
  rw [e1, e2] at hs
  change _ = ∑ a, ∑ b, (if hrel G u (fun x => x ≠ v) a b then
      hphi G u (fun x => x ≠ v) p a * hphi G u (fun x => x ≠ v) p b else 0) +
    ∑ a, ∑ b, (if hrel G v (fun x => x ≠ u) a b then
      hphi G v (fun x => x ≠ u) q a * hphi G v (fun x => x ≠ u) q b else 0) + p * q at hs
  change _ = ∑ a, hphi G u (fun x => x ≠ v) p a ^ 2 + ∑ a, hphi G v (fun x => x ≠ u) q a ^ 2 at hn
  rw [push_dot, dot_eq_sum_sq, hn]
  rw [hs] at hq
  linarith

/-- **Edge test.** `λ₁(B₂(uv)) ≤ 3` in Rayleigh form gives `9 (1 - σ_u^v)(1 - σ_v^u) ≥ 1`. -/
theorem edge_test (u v : V) (huv : G.Adj u v)
    (hball : ∀ y : V → ℝ, (∀ w, y w ≠ 0 → InBall2 G u w ∨ InBall2 G v w) →
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 3 * (y ⬝ᵥ y)) :
    1 ≤ 9 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x)) *
      (1 - ∑ x ∈ (G.neighborFinset v).erase u, (1 : ℝ) / (10 - G.degree x)) := by
  have hsu := vertex_test G u fun y hy => hball y fun w hw => Or.inl (hy w hw)
  have hdv := star_test G v fun y hy => hball y fun w hw => Or.inr (by
    rcases hy w hw with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h))
  have hxv : 0 < (1 : ℝ) / (10 - G.degree v) := by
    have : (G.degree v : ℝ) ≤ 9 := by exact_mod_cast hdv
    apply div_pos one_pos
    linarith
  have hsig : ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x) =
      ∑ x ∈ G.neighborFinset u, (1 : ℝ) / (10 - G.degree x) - 1 / (10 - G.degree v) :=
    Finset.sum_erase_eq_sub ((G.mem_neighborFinset u v).2 huv)
  have htu0 : 0 < 1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x) := by
    rw [hsig]
    linarith
  have h1 := hball _ (edge_support G u v 1
    (3 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x))))
  have h2 := edge_gap G u v huv 1
    (3 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x)))
  generalize ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x) = S at htu0 h1 h2 ⊢
  generalize ∑ x ∈ (G.neighborFinset v).erase u, (1 : ℝ) / (10 - G.degree x) = S' at h1 h2 ⊢
  have h3 : 3 * (1 - S) * (1 - 9 * (1 - S) * (1 - S')) ≤ 0 := by nlinarith [h1, h2]
  by_contra hne
  push Not at hne
  have : 0 < 3 * (1 - S) * (1 - 9 * (1 - S) * (1 - S')) := by
    apply mul_pos (by linarith)
    linarith
  linarith

/-- **Strict edge test.** `λ₁(B₂(uv)) < 3` in Rayleigh form gives `9 (1 - σ_u^v)(1 - σ_v^u) > 1`. -/
theorem edge_test_strict (u v : V) (huv : G.Adj u v)
    (hball : ∀ y : V → ℝ, y ≠ 0 → (∀ w, y w ≠ 0 → InBall2 G u w ∨ InBall2 G v w) →
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) < 3 * (y ⬝ᵥ y)) :
    1 < 9 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x)) *
      (1 - ∑ x ∈ (G.neighborFinset v).erase u, (1 : ℝ) / (10 - G.degree x)) := by
  have hweak : ∀ y : V → ℝ, (∀ w, y w ≠ 0 → InBall2 G u w ∨ InBall2 G v w) →
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 3 * (y ⬝ᵥ y) := by
    intro y hy
    by_cases h0 : y = 0
    · rw [h0]
      simp
    · exact (hball y h0 hy).le
  have hsu := vertex_test G u fun y hy => hweak y fun w hw => Or.inl (hy w hw)
  have hdv := star_test G v fun y hy => hweak y fun w hw => Or.inr (by
    rcases hy w hw with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h))
  have hxv : 0 < (1 : ℝ) / (10 - G.degree v) := by
    have : (G.degree v : ℝ) ≤ 9 := by exact_mod_cast hdv
    apply div_pos one_pos
    linarith
  have hsig : ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x) =
      ∑ x ∈ G.neighborFinset u, (1 : ℝ) / (10 - G.degree x) - 1 / (10 - G.degree v) :=
    Finset.sum_erase_eq_sub ((G.mem_neighborFinset u v).2 huv)
  have htu0 : 0 < 1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x) := by
    rw [hsig]
    linarith
  have hne : push (eproj u v) (ephi G u v 1
      (3 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x)))) ≠ 0 := by
    intro h
    have hpos := Finset.sum_nonneg fun a (_ : a ∈ (univ : Finset (Node V))) =>
      sq_nonneg (ephi G u v 1
        (3 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x))) (false, a))
    have hd := push_dot (eproj u v) (ephi G u v 1
      (3 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x))))
    rw [h, dotProduct_zero, dot_eq_sum_sq, enorm_sum, hnorm_sum] at hd
    have h0 : ephi G u v 1
        (3 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x)))
        (true, none) = 1 := rfl
    rw [h0] at hd
    have h2 := Finset.sum_nonneg fun x (_ : x ∈ (univ : Finset V)) =>
      sq_nonneg (ephi G u v 1
        (3 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x)))
        (true, some (Sum.inl x)))
    have h3 := Finset.sum_nonneg fun x (_ : x ∈ (univ : Finset V)) =>
      Finset.sum_nonneg fun y (_ : y ∈ (univ : Finset V)) =>
        sq_nonneg (ephi G u v 1
          (3 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x)))
          (true, some (Sum.inr (x, y))))
    linarith
  have h1 := hball _ hne (edge_support G u v 1
    (3 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x))))
  have h2 := edge_gap G u v huv 1
    (3 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x)))
  generalize ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x) = S at htu0 h1 h2 ⊢
  generalize ∑ x ∈ (G.neighborFinset v).erase u, (1 : ℝ) / (10 - G.degree x) = S' at h1 h2 ⊢
  have h3 : 3 * (1 - S) * (1 - 9 * (1 - S) * (1 - S')) < 0 := by nlinarith [h1, h2]
  by_contra hne'
  push Not at hne'
  have : 0 ≤ 3 * (1 - S) * (1 - 9 * (1 - S) * (1 - S')) := by
    apply mul_nonneg (by linarith)
    linarith
  linarith

/-! ### Strictness: the ball plus one outside vertex -/

omit [Fintype V] in
theorem push_pos {P : Type*} [Fintype P] (π : P → V) (φ : P → ℝ) (a : P) (ha : φ a ≠ 0) :
    0 < push π φ (π a) := by
  classical
  unfold push
  apply Real.sqrt_pos.2
  exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 ha)))
    (Finset.single_le_sum (fun p _ => sq_nonneg (φ p)) (mem_filter.2 ⟨mem_univ a, rfl⟩))

theorem perturb (A : Matrix V V ℝ) (hA : Aᵀ = A) (w : V) (hww : A w w = 0) (z : V → ℝ)
    (hzw : z w = 0) (ε : ℝ) :
    (z + ε • Pi.single w 1) ⬝ᵥ (A *ᵥ (z + ε • Pi.single w 1)) -
        3 * ((z + ε • Pi.single w 1) ⬝ᵥ (z + ε • Pi.single w 1)) =
      (z ⬝ᵥ (A *ᵥ z) - 3 * (z ⬝ᵥ z)) + 2 * ε * (A *ᵥ z) w - 3 * ε ^ 2 := by
  have h1 : (Pi.single w 1 : V → ℝ) ⬝ᵥ (A *ᵥ z) = (A *ᵥ z) w := by
    rw [single_dotProduct, one_mul]
  have h2 : z ⬝ᵥ (A *ᵥ (Pi.single w 1 : V → ℝ)) = (A *ᵥ z) w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_single, mul_one]
  have h3 : (Pi.single w 1 : V → ℝ) ⬝ᵥ (A *ᵥ (Pi.single w 1 : V → ℝ)) = 0 := by
    rw [single_dotProduct, one_mul, mulVec_single_one]
    exact hww
  have h4 : z ⬝ᵥ (Pi.single w 1 : V → ℝ) = 0 := by rw [dotProduct_single, hzw, zero_mul]
  have h5 : (Pi.single w 1 : V → ℝ) ⬝ᵥ z = 0 := by rw [single_dotProduct, hzw, mul_zero]
  have h6 : (Pi.single w 1 : V → ℝ) ⬝ᵥ (Pi.single w 1 : V → ℝ) = 1 := by
    rw [single_dotProduct, Pi.single_eq_same, one_mul]
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, h1, h2, h3, h4, h5, h6]
  ring

omit [DecidableEq V] in
theorem adj_lower (z : V → ℝ) (hz : ∀ x, 0 ≤ z x) (s w : V) (hsw : G.Adj s w) :
    z s ≤ (G.adjMatrix ℝ *ᵥ z) w := by
  classical
  have h := Finset.single_le_sum (s := univ) (f := fun x => G.adjMatrix ℝ w x * z x)
    (fun x _ => mul_nonneg (by rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num) (hz x))
    (mem_univ s)
  simp only [SimpleGraph.adjMatrix_apply, if_pos hsw.symm, one_mul] at h
  exact h

omit [DecidableEq V] in
/-- If the Rayleigh bound holds on a set `S ∪ {w}` with `w ∉ S` adjacent to a point `s` of `S`, and
`z`
is supported on `S`, nonnegative, positive at `s`, then `z ⬝ A z - 3 z ⬝ z < 0`. -/
theorem strict_of_plus (z : V → ℝ) (S : V → Prop) (w s : V) (hzS : ∀ x, z x ≠ 0 → S x)
    (hw : ¬ S w) (hz : ∀ x, 0 ≤ z x) (hzs : 0 < z s) (hsw : G.Adj s w)
    (hball : ∀ y : V → ℝ, (∀ x, y x ≠ 0 → S x ∨ x = w) →
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 3 * (y ⬝ᵥ y)) :
    z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) - 3 * (z ⬝ᵥ z) < 0 := by
  classical
  have hzw : z w = 0 := by
    by_contra h
    exact hw (hzS w h)
  have hc := adj_lower G z hz s w hsw
  have hp := perturb (G.adjMatrix ℝ) (SimpleGraph.transpose_adjMatrix G) w
    (by simp [SimpleGraph.adjMatrix_apply]) z hzw ((G.adjMatrix ℝ *ᵥ z) w / 3)
  have hy := hball (z + ((G.adjMatrix ℝ *ᵥ z) w / 3) • Pi.single w 1) (by
    intro x hx
    by_cases hxw : x = w
    · exact Or.inr hxw
    · left
      apply hzS x
      intro hzx
      apply hx
      simp [hzx, hxw])
  nlinarith [hp, hy, hc, hzs]

omit [DecidableEq V] in
theorem aa_ne_zero (x : V) (hx : G.degree x ≠ 10) : aa G x ≠ 0 := by
  classical
  unfold aa
  apply div_ne_zero (by norm_num)
  intro h
  apply hx
  have : (G.degree x : ℝ) = 10 := by linarith
  exact_mod_cast this

theorem vertex_pos (v s : V) (hs : InBall2 G v s) (hdeg : ∀ u, G.Adj v u → G.degree u ≠ 10) :
    0 < push (hproj v) (hphi G v (fun _ => True) 1) s := by
  rcases hs with rfl | h | ⟨u, hu, hus⟩
  · exact push_pos (hproj s) _ none (by simp [hphi])
  · refine push_pos (hproj v) _ (some (Sum.inl s)) ?_
    simp only [hphi, if_pos (And.intro h trivial), mul_one]
    exact aa_ne_zero G s (hdeg s h)
  · by_cases hsv : s = v
    · subst hsv
      exact push_pos (hproj s) _ none (by simp [hphi])
    · refine push_pos (hproj v) _ (some (Sum.inr (u, s))) ?_
      simp only [hphi, if_pos (And.intro (And.intro hu trivial) (And.intro hus hsv)), mul_one]
      exact div_ne_zero (aa_ne_zero G u (hdeg u hu)) (by norm_num)

omit [DecidableEq V] in
/-- **Strict vertex test from one more vertex.** -/
theorem vertex_test_plus (v w s : V) (hw : ¬ InBall2 G v w) (hs : InBall2 G v s) (hsw : G.Adj s w)
    (hdeg : ∀ u, G.Adj v u → G.degree u ≠ 10)
    (hball : ∀ y : V → ℝ, (∀ x, y x ≠ 0 → InBall2 G v x ∨ x = w) →
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 3 * (y ⬝ᵥ y)) :
    ∑ u ∈ G.neighborFinset v, (1 : ℝ) / (10 - G.degree u) < 1 := by
  classical
  have h1 := strict_of_plus G (push (hproj v) (hphi G v (fun _ => True) 1)) (InBall2 G v) w s
    (vertex_support G v) hw (fun x => Real.sqrt_nonneg _) (vertex_pos G v s hs hdeg) hsw hball
  have h2 := vertex_gap G v
  linarith

theorem edge_pos (u v : V) (q : ℝ) (hq : q ≠ 0) (hdeg : ∀ x, G.degree x ≠ 10) (s : V)
    (hs : InBall2 G u s ∨ InBall2 G v s) : 0 < push (eproj u v) (ephi G u v 1 q) s := by
  have T0 : 0 < push (eproj u v) (ephi G u v 1 q) u :=
    push_pos (eproj u v) _ (true, none) (by simp [ephi, hphi])
  have F0 : 0 < push (eproj u v) (ephi G u v 1 q) v :=
    push_pos (eproj u v) _ (false, none) (by simpa [ephi, hphi] using hq)
  have T1 : ∀ x, G.Adj u x → x ≠ v → 0 < push (eproj u v) (ephi G u v 1 q) x := by
    intro x hx hxv
    refine push_pos (eproj u v) _ (true, some (Sum.inl x)) ?_
    simp only [ephi, hphi, if_pos (And.intro hx hxv), mul_one]
    exact aa_ne_zero G x (hdeg x)
  have F1 : ∀ x, G.Adj v x → x ≠ u → 0 < push (eproj u v) (ephi G u v 1 q) x := by
    intro x hx hxu
    refine push_pos (eproj u v) _ (false, some (Sum.inl x)) ?_
    simp only [ephi, hphi, if_pos (And.intro hx hxu)]
    exact mul_ne_zero (aa_ne_zero G x (hdeg x)) hq
  have T2 : ∀ x y, G.Adj u x → x ≠ v → G.Adj x y → y ≠ u →
      0 < push (eproj u v) (ephi G u v 1 q) y := by
    intro x y hx hxv hxy hyu
    refine push_pos (eproj u v) _ (true, some (Sum.inr (x, y))) ?_
    simp only [ephi, hphi, if_pos (And.intro (And.intro hx hxv) (And.intro hxy hyu)), mul_one]
    exact div_ne_zero (aa_ne_zero G x (hdeg x)) (by norm_num)
  have F2 : ∀ x y, G.Adj v x → x ≠ u → G.Adj x y → y ≠ v →
      0 < push (eproj u v) (ephi G u v 1 q) y := by
    intro x y hx hxu hxy hyv
    refine push_pos (eproj u v) _ (false, some (Sum.inr (x, y))) ?_
    simp only [ephi, hphi, if_pos (And.intro (And.intro hx hxu) (And.intro hxy hyv))]
    exact div_ne_zero (mul_ne_zero (aa_ne_zero G x (hdeg x)) hq) (by norm_num)
  rcases hs with (h | h | ⟨x, hx, hxs⟩) | (h | h | ⟨x, hx, hxs⟩)
  · rw [h]
    exact T0
  · by_cases hsv : s = v
    · rw [hsv]
      exact F0
    · exact T1 s h hsv
  · by_cases hsu : s = u
    · rw [hsu]
      exact T0
    · by_cases hxv : x = v
      · rw [hxv] at hxs
        by_cases hsv : s = v
        · rw [hsv]
          exact F0
        · exact F1 s hxs hsu
      · exact T2 x s hx hxv hxs hsu
  · rw [h]
    exact F0
  · by_cases hsu : s = u
    · rw [hsu]
      exact T0
    · exact F1 s h hsu
  · by_cases hsv : s = v
    · rw [hsv]
      exact F0
    · by_cases hxu : x = u
      · rw [hxu] at hxs
        by_cases hsu : s = u
        · rw [hsu]
          exact T0
        · exact T1 s hxs hsv
      · exact F2 x s hx hxu hxs hsv

/-- **Strict edge test from one more vertex.** -/
theorem edge_test_plus (u v w s : V) (huv : G.Adj u v) (hw : ¬ (InBall2 G u w ∨ InBall2 G v w))
    (hs : InBall2 G u s ∨ InBall2 G v s) (hsw : G.Adj s w) (hdeg : ∀ x, G.degree x ≤ 9)
    (hball : ∀ y : V → ℝ, (∀ x, y x ≠ 0 → (InBall2 G u x ∨ InBall2 G v x) ∨ x = w) →
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 3 * (y ⬝ᵥ y)) :
    1 < 9 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x)) *
      (1 - ∑ x ∈ (G.neighborFinset v).erase u, (1 : ℝ) / (10 - G.degree x)) := by
  have hb : ∀ y : V → ℝ, (∀ x, y x ≠ 0 → InBall2 G u x ∨ InBall2 G v x) →
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 3 * (y ⬝ᵥ y) := fun y hy => hball y fun x hx => Or.inl (hy x hx)
  have hd10 : ∀ x, G.degree x ≠ 10 := fun x => by have := hdeg x; omega
  have hsu := vertex_test G u fun y hy => hb y fun x hx => Or.inl (hy x hx)
  have hxv : 0 < (1 : ℝ) / (10 - G.degree v) := by
    have : (G.degree v : ℝ) ≤ 9 := by exact_mod_cast hdeg v
    apply div_pos one_pos
    linarith
  have hsig : ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x) =
      ∑ x ∈ G.neighborFinset u, (1 : ℝ) / (10 - G.degree x) - 1 / (10 - G.degree v) :=
    Finset.sum_erase_eq_sub ((G.mem_neighborFinset u v).2 huv)
  have htu0 : 0 < 1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x) := by
    rw [hsig]
    linarith
  have hq : 3 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x)) ≠ 0 := by
    positivity
  have h1 := strict_of_plus G _ (fun x => InBall2 G u x ∨ InBall2 G v x) w s
    (edge_support G u v 1 _) hw (fun x => Real.sqrt_nonneg _)
    (edge_pos G u v _ hq hd10 s hs) hsw hball
  have h2 := edge_gap G u v huv 1
    (3 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x)))
  generalize ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℝ) / (10 - G.degree x) = S at htu0 h1 h2 ⊢
  generalize ∑ x ∈ (G.neighborFinset v).erase u, (1 : ℝ) / (10 - G.degree x) = S' at h1 h2 ⊢
  have h3 : 3 * (1 - S) * (1 - 9 * (1 - S) * (1 - S')) < 0 := by nlinarith [h1, h2]
  by_contra hne
  push Not at hne
  have : 0 ≤ 3 * (1 - S) * (1 - 9 * (1 - S) * (1 - S')) := by
    apply mul_nonneg (by linarith)
    linarith
  linarith

end Tree

end EquiangularSeventh.BallTests
