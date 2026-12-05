import GolombRuler.Finite
import GolombRuler.Real

/-!
# The main theorems

The largest gap and the uniform distribution of a dense ruler.
-/

set_option autoImplicit false

open MeasureTheory Finset

open scoped NNReal ENNReal

namespace GolombRuler

/-- A strong WT-triple has a witness. -/
theorem StrongWTTriple.witness {υ α β : ℝ} (h : StrongWTTriple υ α β) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (σ : ℝ)
      (w t : Ω → ℝ → ℝ≥0∞), Witness P υ α β σ w t := by
  obtain ⟨hυ, hα, hβ, Ω, mΩ, P, hP, σ, w, t, h1, h2, h3, h4, -, h6, h7, h8, h9, h10⟩ := h
  refine ⟨Ω, mΩ, P, hP, σ, fun ω x => w ω x, fun ω x => t ω x, hυ, hα, hβ, h1, ?_, ?_, ?_, ?_, h7,
    h8, h9, h10⟩
  · exact h2.coe_nnreal_ennreal
  · exact h3.coe_nnreal_ennreal
  · intro ω x hx
    rw [h4 ω x hx, ENNReal.coe_zero]
  · intro ω x hx
    rw [h6 ω x hx, ENNReal.coe_one]

section Rulers

variable {γ : ℕ} {A : Finset ℤ}

theorem affine_injective {c e : ℤ} (he : e * e = 1) :
    Function.Injective fun x : ℤ => c + e * x := by
  intro x y hxy
  have h : e * x = e * y := add_left_cancel hxy
  calc x = e * (e * x) := by rw [← mul_assoc, he, one_mul]
    _ = e * (e * y) := by rw [h]
    _ = y := by rw [← mul_assoc, he, one_mul]

/-- A shift or a reflection of a ruler is a ruler. -/
theorem IsGolomb.affine (hA : IsGolomb γ A) {c e : ℤ} (he : e * e = 1) :
    IsGolomb γ (A.image fun x => c + e * x) := by
  intro d hd
  have hne : e * d ≠ 0 := by
    intro h
    have : d = e * (e * d) := by rw [← mul_assoc, he, one_mul]
    rw [h, mul_zero] at this
    omega
  refine le_trans ?_ (card_diff_le hA hne)
  refine le_trans (card_le_card ?_)
    (card_image_le (f := fun p : ℤ × ℤ => (c + e * p.1, c + e * p.2)))
  intro p hp
  simp only [mem_filter, mem_product, mem_image] at hp ⊢
  obtain ⟨⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩, hxy⟩ := hp
  refine ⟨(x, y), ⟨⟨hx, hy⟩, ?_⟩, Prod.ext hx' hy'⟩
  have h1 : e * (x - y) = d := by
    rw [← hxy, ← hx', ← hy']
    ring
  simp only
  rw [← h1, ← mul_assoc, he, one_mul]

theorem card_affine {c e : ℤ} (he : e * e = 1) : #(A.image fun x => c + e * x) = #A :=
  card_image_of_injective _ (affine_injective he)

theorem mark_mem (i : Fin #A) : mark A i ∈ A := orderEmbOfFin_mem A rfl i

theorem exists_mark {x : ℤ} (hx : x ∈ A) : ∃ i : Fin #A, mark A i = x := by
  have h : x ∈ Set.range (A.orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]
    exact hx
  exact h

theorem mark_le {i j : Fin #A} (h : i ≤ j) : mark A i ≤ mark A j :=
  (A.orderEmbOfFin rfl).monotone h

theorem mark_lt {i j : Fin #A} (h : i < j) : mark A i < mark A j :=
  (A.orderEmbOfFin rfl).strictMono h

/-- The number of elements up to a mark. -/
theorem card_le_mark (i : Fin #A) : #{a ∈ A | a < mark A i + 1} = (i : ℕ) + 1 := by
  have e : {a ∈ A | a < mark A i + 1} = (Finset.Iic i).image (mark A) := by
    ext a
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨ha, hlt⟩
      obtain ⟨j, rfl⟩ := exists_mark ha
      refine ⟨j, mem_Iic.2 ?_, rfl⟩
      by_contra hij
      have := mark_lt (not_le.1 hij)
      omega
    · rintro ⟨j, hj, rfl⟩
      have := mark_le (mem_Iic.1 hj)
      exact ⟨mark_mem j, by omega⟩
  have hinj : Function.Injective (mark A) := (A.orderEmbOfFin rfl).injective
  rw [e, card_image_of_injective _ hinj, Fin.card_Iic]

/-- The number of elements after a mark, in the reflected ruler. -/
theorem card_reflect (i : Fin #A) (M : ℤ) :
    #{a ∈ A.image (fun x => M + -1 * x) | a < M - mark A i} + ((i : ℕ) + 1) = #A := by
  have e : {a ∈ A.image (fun x => M + -1 * x) | a < M - mark A i} =
      {a ∈ A | ¬ a < mark A i + 1}.image (fun x => M + -1 * x) := by
    ext a
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hlt⟩
      exact ⟨x, ⟨hx, by omega⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, by omega⟩
  rw [e, card_affine (by norm_num), ← card_le_mark i, add_comm]
  exact card_filter_add_card_filter_not _

end Rulers

section Powers

variable {k : ℝ}

theorem pow_three_halves (hk : 1 ≤ k) : k ^ (3 / 2 : ℝ) = k * √k := by
  have h : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [h, Real.rpow_add (by linarith), Real.rpow_one, Real.sqrt_eq_rpow]

theorem pow_seven_quarters (hk : 1 ≤ k) : (k ^ (7 / 4 : ℝ)) ^ 2 = k ^ 2 * (k * √k) := by
  rw [← pow_three_halves hk, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
    ← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
  norm_num

theorem one_le_root (hk : 1 ≤ k) : 1 ≤ √k := Real.one_le_sqrt.2 hk

theorem three_halves_le (hk : 1 ≤ k) : k * √k ≤ k ^ 2 := by
  have h1 := Real.sq_sqrt (show 0 ≤ k by linarith)
  have h2 := one_le_root hk
  nlinarith

end Powers

section Bounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {υ α β σ : ℝ} {w t : Ω → ℝ → ℝ≥0∞} {γ : ℕ} {A : Finset ℤ}

/-- The constant of the deficit. -/
noncomputable def deficitConst (υ α β b g : ℝ) : ℝ :=
  √(2 * √(α * β) - b) + √(g + √(α * β) * (√(α * β) + |b|) + √(α * β) * g) +
    max (2 * √(α * β) - b) 0 + (g + √(α * β) * (√(α * β) + |b|) + √(α * β) * g) +
    3 / 2 * (√(α * β) + (1 + √(α * β)) * (|b| + g + (α + υ) * β / √(α * β)))

theorem deficitConst_nonneg (hυ : 0 < υ) (hα : 0 < α) (hβ : 0 < β) {b g : ℝ} (hg : 1 ≤ g) :
    0 ≤ deficitConst υ α β b g := by
  have h1 : 0 < √(α * β) := Real.sqrt_pos.2 (mul_pos hα hβ)
  have h2 := abs_nonneg b
  have h3 : 0 ≤ max (2 * √(α * β) - b) 0 := le_max_right _ _
  unfold deficitConst
  positivity

/-- The bound for the deficit of an initial interval of a ruler. -/
theorem deficit (W : Witness P υ α β σ w t) (hA : IsGolomb γ A) (hγ : 1 ≤ γ) (hk : γ ≤ #A)
    {N N₀ : ℤ} (hAN : ∀ a ∈ A, 0 ≤ a ∧ a < N) (h0 : 0 ≤ N₀) (hN0 : 0 ≤ N) {b δ ℓ : ℝ}
    (hN : (γ : ℝ) * N ≤ (#A : ℝ) ^ 2 - b * ((#A : ℝ) * √(#A)) + γ)
    (hσ : σ ≤ N * scale γ (√(α * β)) β (#A) (√(#A))) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hℓ : (#{a ∈ A | a < N₀} : ℝ) = ℓ)
    (hS : ℓ * (#A - ℓ) ≤ δ * (1 - δ) * (#A : ℝ) ^ 2 + #A) :
    (γ : ℝ) * (ℓ / #A * N - N₀) ≤
      (#A : ℝ) ^ (7 / 4 : ℝ) * √(δ * (1 - δ)) * √(2 * √(α * β) - b) +
        deficitConst υ α β b γ * ((#A : ℝ) * √(#A)) := by
  have hυ := W.pos
  have hα := W.alpha_pos
  have hβ := W.beta_pos
  have hγ' : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  have hk' : (γ : ℝ) ≤ #A := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ #A := hγ'.trans hk'
  have hr1 := one_le_root hk1
  have hrk : √(#A : ℝ) ^ 2 = #A := Real.sq_sqrt (by linarith)
  have hμ : 0 < √(α * β) := Real.sqrt_pos.2 (mul_pos hα hβ)
  have hμ2 : √(α * β) ^ 2 = α * β := Real.sq_sqrt (mul_pos hα hβ).le
  have hC := deficitConst_nonneg hυ hα hβ (b := b) hγ'
  have hℓ0 : 0 ≤ ℓ := by
    rw [← hℓ]
    positivity
  have hℓk : ℓ ≤ #A := by
    rw [← hℓ]
    exact_mod_cast card_filter_le _ _
  have hN0' : (0 : ℝ) ≤ N := by exact_mod_cast hN0
  have hKpos : 0 ≤ (#A : ℝ) * √(#A) := by positivity
  rcases lt_or_ge (ℓ / #A * N - N₀) 0 with hneg | hD
  · have h1 : (γ : ℝ) * (ℓ / #A * N - N₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le
    refine h1.trans ?_
    positivity
  have hs := scale_pos hγ' hμ hβ hk1 hr1
  have hpar : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → 2 * θ * ((γ : ℝ) * (ℓ / #A * N - N₀)) ≤
      (max (2 * √(α * β) - b) 0 * ((#A : ℝ) * √(#A)) +
        (γ + √(α * β) * (√(α * β) + |b|) + √(α * β) * γ) * #A) + θ ^ 2 * (ℓ * (#A - ℓ)) +
        3 * θ * ((√(α * β) + (1 + √(α * β)) * (|b| + γ + (α + υ) * β / √(α * β))) *
          ((#A : ℝ) * √(#A))) := by
    intro θ hθ0 hθ1
    have key := cut_inequality W hA hk hs hAN h0 hσ hθ0
    rw [hℓ] at key
    have h1 := cut_real hγ' hμ hβ hα hυ hk' hr1 hrk hμ2 hℓ0 hℓk hN0' hN hD hθ0 hθ1 key
    have h2 : (2 * √(α * β) - b) * ((#A : ℝ) * √(#A)) ≤
        max (2 * √(α * β) - b) 0 * ((#A : ℝ) * √(#A)) := by
      gcongr
      exact le_max_left _ _
    linarith
  set c := (γ : ℝ) + √(α * β) * (√(α * β) + |b|) + √(α * β) * γ with hc
  have hc0 : 0 < c := by
    have := abs_nonneg b
    positivity
  have hκ0 : 0 ≤ max (2 * √(α * β) - b) 0 := le_max_right _ _
  have hM : 0 < max (2 * √(α * β) - b) 0 * ((#A : ℝ) * √(#A)) + c * #A := by
    have : 0 < c * (#A : ℝ) := by positivity
    positivity
  have h1 := choose_parameter hM hpar
  have h2 := sqrt_bound (κ := 2 * √(α * β) - b) hk1 hr1 hrk hc0.le hδ0 hδ hℓ0 hℓk
    (Real.rpow_nonneg (by linarith) _) (pow_seven_quarters hk1) hS
  have h3 : c * (#A : ℝ) ≤ c * ((#A : ℝ) * √(#A)) := by
    gcongr
    nlinarith
  refine h1.trans ?_
  unfold deficitConst
  rw [← hc]
  linarith

/-- The largest mark. -/
theorem le_last {j : Fin #A} (hj : (j : ℕ) + 1 = #A) {a : ℤ} (ha : a ∈ A) : a ≤ mark A j := by
  obtain ⟨l, rfl⟩ := exists_mark ha
  refine mark_le ?_
  have := l.2
  rw [Fin.le_def]
  omega

/-- A long ruler at the chosen scale. -/
theorem long_of_large (W : Witness P υ α β σ w t) (hA : IsGolomb γ A) (hγ : 1 ≤ γ) (hk : γ ≤ #A)
    {N : ℤ} (hAN : ∀ a ∈ A, 0 ≤ a ∧ a < N) (hN0 : 0 ≤ N)
    (hlarge : (β / √(α * β) * (1 + √(α * β)) * (σ + 2 * υ)) ^ 2 < #A) :
    σ ≤ N * scale γ (√(α * β)) β (#A) (√(#A)) := by
  have hυ := W.pos
  have hβ := W.beta_pos
  have hγ' : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  have hk' : (γ : ℝ) ≤ #A := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ #A := hγ'.trans hk'
  have hr1 := one_le_root hk1
  have hrk : √(#A : ℝ) ^ 2 = #A := Real.sq_sqrt (by linarith)
  have hμ : 0 < √(α * β) := Real.sqrt_pos.2 (mul_pos W.alpha_pos hβ)
  have hs := scale_pos hγ' hμ hβ hk1 hr1
  have hN' : (0 : ℝ) ≤ N := by exact_mod_cast hN0
  by_contra hcon
  have key := gap_inequality_const W hA hk hs (N₁ := N) (N₂ := N)
    (fun a ha => Or.inl (hAN a ha)) hN0 le_rfl
  rw [add_sub_cancel_right] at key
  have hZ0 : 0 ≤ (N : ℝ) * scale γ (√(α * β)) β (#A) (√(#A)) + 2 * υ := by positivity
  have h1 := short_real hγ' hμ hβ hk' hr1 hrk hZ0 (c := σ + 2 * υ) (by linarith) key
  have h2 : (#A : ℝ) ≤ (β / √(α * β) * (1 + √(α * β)) * (σ + 2 * υ)) ^ 2 := by
    conv_lhs => rw [← hrk]
    exact pow_le_pow_left₀ (by linarith) h1 2
  linarith

/-- The distribution of a large ruler. -/
theorem distribution_large (W : Witness P υ α β σ w t) (hA : IsGolomb γ A) (hγ : 1 ≤ γ)
    (hk : γ ≤ #A) {b δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hpos : ∀ x ∈ A, 0 ≤ x)
    (hdiam : ∀ x ∈ A, (x : ℝ) ≤ ((#A : ℝ) ^ 2 - b * ((#A : ℝ) * √(#A))) / γ) {i j : Fin #A}
    (hj : (j : ℕ) + 1 = #A)
    (hmin : min ((i : ℝ) + 1) (#A - ((i : ℝ) + 1)) ≤ δ * (#A + 1))
    (hlarge : (β / √(α * β) * (1 + √(α * β)) * (σ + 2 * υ)) ^ 2 < #A) :
    |(mark A i : ℝ) - ((i : ℝ) + 1) / #A * mark A j| <
      (#A : ℝ) ^ (7 / 4 : ℝ) * √(δ * (1 - δ)) * √(2 * √(α * β) - b) / γ +
        (deficitConst υ α β b γ + 2) * ((#A : ℝ) * √(#A)) := by
  have hγ' : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  have hk' : (γ : ℝ) ≤ #A := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ #A := hγ'.trans hk'
  have hk0 : (0 : ℝ) < #A := by linarith
  have hr1 := one_le_root hk1
  have hC := deficitConst_nonneg W.pos W.alpha_pos W.beta_pos (b := b) hγ'
  have hi0 := hpos _ (mark_mem i)
  have hiM := le_last hj (mark_mem i)
  have hdM := hdiam _ (mark_mem j)
  have hℓk : (i : ℝ) + 1 ≤ #A := by exact_mod_cast i.2
  have hℓ0 : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
  have hAN : ∀ a ∈ A, 0 ≤ a ∧ a < mark A j + 1 := fun a ha =>
    ⟨hpos a ha, by have := le_last hj ha; omega⟩
  have hN0 : 0 ≤ mark A j + 1 := by omega
  have hlong := long_of_large W hA hγ hk hAN hN0 hlarge
  have hNb : (γ : ℝ) * ((mark A j + 1 : ℤ) : ℝ) ≤
      (#A : ℝ) ^ 2 - b * ((#A : ℝ) * √(#A)) + γ := by
    rw [le_div_iff₀ (by linarith)] at hdM
    push_cast
    linarith
  have hS := product_le hk1 hδ0 hδ hℓ0 hℓk hmin
  have hS' : (#A - ((i : ℝ) + 1)) * (#A - (#A - ((i : ℝ) + 1))) ≤
      δ * (1 - δ) * (#A : ℝ) ^ 2 + #A := by
    rw [sub_sub_cancel, mul_comm]
    exact hS
  have hcount : (#{a ∈ A | a < mark A i + 1} : ℝ) = (i : ℝ) + 1 := by
    rw [card_le_mark]
    push_cast
    ring
  have d1 := deficit W hA hγ hk hAN (N₀ := mark A i + 1) (by omega) hN0 hNb hlong hδ0 hδ
    hcount hS
  -- the reflected ruler
  obtain ⟨B, hBdef⟩ : ∃ B, B = A.image fun x => mark A j + -1 * x := ⟨_, rfl⟩
  have hB : #B = #A := by rw [hBdef]; exact card_affine (by norm_num)
  have hBG : IsGolomb γ B := by rw [hBdef]; exact hA.affine (by norm_num)
  have hBN : ∀ a ∈ B, 0 ≤ a ∧ a < mark A j + 1 := by
    intro a ha
    rw [hBdef] at ha
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    have h1 := hpos x hx
    have h2 := le_last hj hx
    constructor <;> omega
  have hcount' : (#{a ∈ B | a < mark A j - mark A i} : ℝ) = #A - ((i : ℝ) + 1) := by
    have := card_reflect i (mark A j)
    rw [← hBdef] at this
    rw [eq_sub_iff_add_eq]
    exact_mod_cast this
  have d2 := deficit (A := B) W hBG hγ (by rw [hB]; exact hk) hBN
    (N₀ := mark A j - mark A i) (by omega) hN0 (b := b) (δ := δ)
    (by rw [hB]; exact hNb) (by rw [hB]; exact hlong) hδ0 hδ hcount' (by rw [hB]; exact hS')
  rw [hB, sub_div, div_self hk0.ne'] at d2
  push_cast at d1 d2
  exact two_sided hγ' hC (by nlinarith) (by positivity) ((div_le_one hk0).2 hℓk) d1 d2

/-- The distribution of a small ruler. -/
theorem distribution_small (hγ : 1 ≤ γ) {b k₁ : ℝ} (hpos : ∀ x ∈ A, 0 ≤ x)
    (hdiam : ∀ x ∈ A, (x : ℝ) ≤ ((#A : ℝ) ^ 2 - b * ((#A : ℝ) * √(#A))) / γ) {i j : Fin #A}
    (hj : (j : ℕ) + 1 = #A) (hsmall : (#A : ℝ) ≤ k₁) :
    |(mark A i : ℝ) - ((i : ℝ) + 1) / #A * mark A j| ≤ (1 + |b|) * k₁ ^ 2 := by
  have hγ' : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  have hk1 : (1 : ℝ) ≤ #A := by
    have : 1 ≤ #A := by have := i.2; omega
    exact_mod_cast this
  have hk0 : (0 : ℝ) < #A := by linarith
  have hi0 : (0 : ℝ) ≤ mark A i := by exact_mod_cast hpos _ (mark_mem i)
  have hiM : (mark A i : ℝ) ≤ mark A j := by exact_mod_cast le_last hj (mark_mem i)
  have hq0 : 0 ≤ ((i : ℝ) + 1) / #A := by positivity
  have hq1 : ((i : ℝ) + 1) / #A ≤ 1 := (div_le_one hk0).2 (by exact_mod_cast i.2)
  have h1 : |(mark A i : ℝ) - ((i : ℝ) + 1) / #A * mark A j| ≤ mark A j := by
    have h2 : ((i : ℝ) + 1) / #A * mark A j ≤ 1 * mark A j :=
      mul_le_mul_of_nonneg_right hq1 (by linarith)
    have h3 : 0 ≤ ((i : ℝ) + 1) / #A * mark A j := mul_nonneg hq0 (by linarith)
    rw [abs_le]
    constructor <;> linarith
  refine h1.trans ((hdiam _ (mark_mem j)).trans ((div_le_iff₀ (by linarith)).2 ?_))
  have h3 := three_halves_le hk1
  have h4 : (#A : ℝ) ^ 2 ≤ k₁ ^ 2 := pow_le_pow_left₀ hk0.le hsmall 2
  have hb := abs_nonneg b
  have h5 : -b * ((#A : ℝ) * √(#A)) ≤ |b| * ((#A : ℝ) * √(#A)) :=
    mul_le_mul_of_nonneg_right (neg_le_abs b) (by positivity)
  have h6 : |b| * ((#A : ℝ) * √(#A)) ≤ |b| * k₁ ^ 2 :=
    mul_le_mul_of_nonneg_left (h3.trans h4) hb
  have h7 : 0 ≤ (1 + |b|) * k₁ ^ 2 := by positivity
  have h8 : (1 + |b|) * k₁ ^ 2 * 1 ≤ (1 + |b|) * k₁ ^ 2 * γ :=
    mul_le_mul_of_nonneg_left hγ' h7
  linarith

end Bounds

/-- The first half of the conjecture. -/
theorem main_distribution : StatementDistribution := by
  intro υ α β hT γ hγ b δ hδ0 hδ
  obtain ⟨Ω, mΩ, P, hP, σ, w, t, W⟩ := hT.witness
  have hγ' : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℝ, k₁ =
      max ((β / √(α * β) * (1 + √(α * β)) * (σ + 2 * υ)) ^ 2) (γ : ℝ) := ⟨_, rfl⟩
  have hk₁γ : (γ : ℝ) ≤ k₁ := by rw [hk₁]; exact le_max_right _ _
  have hk₁R : (β / √(α * β) * (1 + √(α * β)) * (σ + 2 * υ)) ^ 2 ≤ k₁ := by
    rw [hk₁]
    exact le_max_left _ _
  have hC := deficitConst_nonneg W.pos W.alpha_pos W.beta_pos (b := b) hγ'
  refine ⟨deficitConst υ α β b γ + 2 + (1 + |b|) * k₁ ^ 2, ?_⟩
  intro A hA _ hpos hdiam i j hj hmin
  have hk1 : (1 : ℝ) ≤ #A := by
    have : 1 ≤ #A := by have := i.2; omega
    exact_mod_cast this
  have hr1 := one_le_root hk1
  rw [pow_three_halves hk1] at hdiam ⊢
  have hK1 : (1 : ℝ) ≤ #A * √(#A) := by nlinarith
  have hb := abs_nonneg b
  have hE : 0 ≤ (1 + |b|) * k₁ ^ 2 := by positivity
  have hF' : (#A : ℝ) ^ (7 / 4 : ℝ) * (√(δ * (1 - δ)) / γ) * √(2 * √(α * β) - b) =
      (#A : ℝ) ^ (7 / 4 : ℝ) * √(δ * (1 - δ)) * √(2 * √(α * β) - b) / γ := by ring
  rw [hF']
  have hF0 : 0 ≤ (#A : ℝ) ^ (7 / 4 : ℝ) * √(δ * (1 - δ)) * √(2 * √(α * β) - b) / γ := by
    positivity
  have hEK := mul_le_mul_of_nonneg_left hK1 hE
  have hCK : 0 ≤ deficitConst υ α β b γ * ((#A : ℝ) * √(#A)) := by positivity
  rcases le_or_gt (#A : ℝ) k₁ with hsmall | hlarge
  · have h1 := distribution_small (i := i) hγ hpos hdiam hj hsmall
    linarith
  · have hkγ : γ ≤ #A := by exact_mod_cast hk₁γ.trans hlarge.le
    have h1 := distribution_large (i := i) W hA hγ hkγ hδ0 hδ hpos hdiam hj hmin
      (hk₁R.trans_lt hlarge)
    linarith

/-- The second half of the conjecture. -/
theorem main_gap : StatementGap := by
  intro υ α β hT γ hγ b
  obtain ⟨Ω, mΩ, P, hP, σ, w, t, W⟩ := hT.witness
  have hυ := W.pos
  have hα := W.alpha_pos
  have hβ := W.beta_pos
  have hσ0 : 0 < σ := by linarith [W.le]
  have hγ' : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  have hγ0 : (0 : ℝ) < γ := by linarith
  have hc : 0 < α + υ := by linarith
  have hμ : 0 < √(β * (α + υ)) := Real.sqrt_pos.2 (mul_pos hβ hc)
  have hμ2 : √(β * (α + υ)) ^ 2 = β * (α + υ) := Real.sq_sqrt (mul_pos hβ hc).le
  set μ := √(β * (α + υ)) with hμdef
  set R := β / μ * (1 + μ) * (2 * σ + 2 * υ) with hR
  have hR0 : 0 < R := by positivity
  set k₁ := max (R ^ 2) γ with hk₁
  have hk₁γ : (γ : ℝ) ≤ k₁ := le_max_right _ _
  have hb := abs_nonneg b
  refine ⟨2 + (1 + 2 * |b|) * k₁ ^ 2, ?_⟩
  intro A hA hdiam i j hij
  have hk1 : (1 : ℝ) ≤ #A := by
    have : 1 ≤ #A := by have := i.2; omega
    exact_mod_cast this
  have hr1 := one_le_root hk1
  have hrk : √(#A : ℝ) ^ 2 = #A := Real.sq_sqrt (by linarith)
  rw [pow_three_halves hk1] at hdiam ⊢
  have hK2 := three_halves_le hk1
  have hKb : b * ((#A : ℝ) * √(#A)) ≤ |b| * ((#A : ℝ) * √(#A)) := by
    gcongr
    exact le_abs_self b
  have hKb' : -(|b| * ((#A : ℝ) * √(#A))) ≤ b * ((#A : ℝ) * √(#A)) := by
    have : -b * ((#A : ℝ) * √(#A)) ≤ |b| * ((#A : ℝ) * √(#A)) := by
      gcongr
      exact neg_le_abs b
    linarith
  rcases le_or_gt (#A : ℝ) k₁ with hsmall | hlarge
  · have h4 : (#A : ℝ) ^ 2 ≤ k₁ ^ 2 := by gcongr
    have hbK : |b| * ((#A : ℝ) * √(#A)) ≤ |b| * k₁ ^ 2 := by
      gcongr
      linarith
    have h5 : ((mark A j - mark A i : ℤ) : ℝ) ≤ (1 + |b|) * k₁ ^ 2 := by
      refine (hdiam _ (mark_mem j) _ (mark_mem i)).trans ((div_le_iff₀ hγ0).2 ?_)
      have : 0 ≤ (1 + |b|) * k₁ ^ 2 := by positivity
      nlinarith
    have h6 : -(|b| * k₁ ^ 2) ≤ (2 * μ - b) * ((#A : ℝ) * √(#A)) / γ := by
      rw [le_div_iff₀ hγ0]
      have h7 : 0 ≤ μ * ((#A : ℝ) * √(#A)) := by positivity
      have h8 : 0 ≤ |b| * k₁ ^ 2 := by positivity
      nlinarith
    linarith
  · have hkγ' : (γ : ℝ) ≤ #A := hk₁γ.trans hlarge.le
    have hkγ : γ ≤ #A := by exact_mod_cast hkγ'
    have hs := scale_pos hγ' hμ hβ hk1 hr1
    have hne : A.Nonempty := ⟨_, mark_mem i⟩
    set m := A.min' hne with hm
    set M := A.max' hne with hM
    have hmin : ∀ a ∈ A, m ≤ a := fun a ha => A.min'_le a ha
    have hmax : ∀ a ∈ A, a ≤ M := fun a ha => A.le_max' a ha
    set B := A.image fun x => -m + 1 * x with hBdef
    have hB : #B = #A := card_affine (by norm_num)
    have hBG : IsGolomb γ B := hA.affine (by norm_num)
    have hBN : ∀ a ∈ B, (0 ≤ a ∧ a < mark A i - m + 1) ∨ (mark A j - m ≤ a ∧ a < M - m + 1) := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      have h1 := hmin x hx
      have h2 := hmax x hx
      obtain ⟨l, rfl⟩ := exists_mark hx
      rcases le_or_gt l i with hl | hl
      · have := mark_le hl
        left
        constructor <;> omega
      · have hjl : j ≤ l := by
          rw [Fin.lt_def] at hl
          rw [Fin.le_def]
          omega
        have := mark_le hjl
        right
        constructor <;> omega
    have hi := hmin _ (mark_mem i)
    have hj := hmax _ (mark_mem j)
    have hN1 : 0 ≤ mark A i - m + 1 := by omega
    have hN2 : mark A j - m ≤ M - m + 1 := by omega
    have hkB : γ ≤ #B := by rw [hB]; exact hkγ
    have hN1' : (0 : ℝ) ≤ ((mark A i - m + 1 : ℤ) : ℝ) := by exact_mod_cast hN1
    have hN2' : ((mark A j - m : ℤ) : ℝ) ≤ ((M - m + 1 : ℤ) : ℝ) := by exact_mod_cast hN2
    have hlong : σ ≤ ((mark A i - m + 1 : ℤ) : ℝ) * scale γ μ β (#A) (√(#A)) ∨
        σ ≤ (((M - m + 1 : ℤ) : ℝ) - ((mark A j - m : ℤ) : ℝ)) * scale γ μ β (#A) (√(#A)) := by
      by_contra hcon
      rw [not_or, not_le, not_le] at hcon
      have key := gap_inequality_const W hBG hkB hs hBN hN1 hN2
      rw [hB] at key
      have hZ0 : 0 ≤ (((mark A i - m + 1 : ℤ) : ℝ) + ((M - m + 1 : ℤ) : ℝ) -
          ((mark A j - m : ℤ) : ℝ)) * scale γ μ β (#A) (√(#A)) + 2 * υ := by
        have : 0 ≤ ((mark A i - m + 1 : ℤ) : ℝ) + ((M - m + 1 : ℤ) : ℝ) -
          ((mark A j - m : ℤ) : ℝ) := by linarith
        positivity
      have h1 := short_real hγ' hμ hβ hkγ' hr1 hrk hZ0 (c := 2 * σ + 2 * υ) (by linarith) key
      have h2 : (#A : ℝ) ≤ R ^ 2 := by
        rw [← hrk]
        gcongr
      have h3 : R ^ 2 ≤ k₁ := le_max_left _ _
      linarith
    have key := gap_inequality W hBG hkB hs hBN hN1 hN2 hlong
    rw [hB] at key
    have hres := gap_real (b := b) (D := ((M - m : ℤ) : ℝ))
      (g := ((mark A j - mark A i : ℤ) : ℝ)) hγ' hμ hβ hkγ' hr1 hrk hc hμ2 (by linarith)
      (hdiam M (A.max'_mem hne) m (A.min'_mem hne)) (by push_cast; ring) key
    have h8 : 0 ≤ (1 + 2 * |b|) * k₁ ^ 2 := by positivity
    linarith

end GolombRuler
