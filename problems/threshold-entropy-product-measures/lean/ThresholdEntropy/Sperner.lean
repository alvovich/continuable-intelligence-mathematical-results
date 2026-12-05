import ThresholdEntropy.Fourier

/-!
# Anticoncentration

Sperner's theorem for a cube of fair bits and its transfer to products of measures on bits that
contain a fair part.
-/

set_option autoImplicit false

namespace ThresholdEntropy

open Finset

variable {n : ℕ}

/-- The central binomial coefficient. -/
theorem centralBinom_sq_le (r : ℕ) : (r.centralBinom : ℝ) ^ 2 * (2 * r + 1) ≤ 16 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h : ((r : ℝ) + 1) * (r + 1).centralBinom = 2 * (2 * r + 1) * r.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ r
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have h1 : ((r : ℝ) + 1) ^ 2 * (((r + 1).centralBinom : ℝ) ^ 2 * (2 * ((r : ℝ) + 1) + 1)) ≤
        (r + 1) ^ 2 * 16 ^ (r + 1) := by
      have e : ((r : ℝ) + 1) ^ 2 * (((r + 1).centralBinom : ℝ) ^ 2 * (2 * ((r : ℝ) + 1) + 1)) =
          4 * (2 * r + 1) * (2 * r + 3) * ((r.centralBinom : ℝ) ^ 2 * (2 * r + 1)) := by
        have e1 : ((r : ℝ) + 1) ^ 2 * ((r + 1).centralBinom : ℝ) ^ 2 =
            (2 * (2 * r + 1) * r.centralBinom) ^ 2 := by rw [← h]; ring
        linear_combination (2 * ((r : ℝ) + 1) + 1) * e1
      rw [e]
      have h2 : 4 * (2 * (r : ℝ) + 1) * (2 * r + 3) * ((r.centralBinom : ℝ) ^ 2 * (2 * r + 1)) ≤
          4 * (2 * r + 1) * (2 * r + 3) * 16 ^ r := by gcongr
      have h3 : 4 * (2 * (r : ℝ) + 1) * (2 * r + 3) * 16 ^ r ≤ (r + 1) ^ 2 * 16 ^ (r + 1) := by
        rw [pow_succ (16 : ℝ)]
        have : (0 : ℝ) < 16 ^ r := by positivity
        nlinarith
      linarith
    push_cast
    exact le_of_mul_le_mul_left h1 (by positivity)

/-- The middle binomial coefficient. -/
theorem choose_half_sq_le (k : ℕ) : ((k.choose (k / 2) : ℕ) : ℝ) ^ 2 * (k + 1) ≤ 4 ^ k := by
  rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
  · have e : 2 * r / 2 = r := by omega
    rw [e]
    have h := centralBinom_sq_le r
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    rw [pow_mul]
    push_cast
    norm_num at h ⊢
    exact h
  · have e : (2 * r + 1) / 2 = r := by omega
    rw [e]
    have h := centralBinom_sq_le (r + 1)
    have h1 : (r + 1).centralBinom = 2 * (2 * r + 1).choose r := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have e2 : 2 * (r + 1) = (2 * r + 1) + 1 := by ring
      rw [e2, Nat.choose_succ_succ, ← Nat.choose_symm_half r]
      ring
    rw [h1] at h
    push_cast at h ⊢
    have h2 : (0 : ℝ) ≤ ((2 * r + 1).choose r : ℝ) ^ 2 := sq_nonneg _
    have e3 : (4 : ℝ) ^ (2 * r + 1) = 16 ^ r * 4 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [e3]
    rw [pow_succ (16 : ℝ)] at h
    nlinarith

theorem choose_half_le (k : ℕ) : ((k.choose (k / 2) : ℕ) : ℝ) ≤ 2 ^ k * (1 / √(k + 1)) := by
  have h := choose_half_sq_le k
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hs : 0 < √((k : ℝ) + 1) := Real.sqrt_pos.2 hk
  refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hk.le, mul_one_div, le_div_iff₀ hk, ← pow_mul,
    mul_comm k 2, pow_mul]
  norm_num
  exact h

/-- Sperner's theorem for families of subsets of a set. -/
theorem sperner_powerset (G : Finset (Fin n)) (A : Finset (Finset (Fin n)))
    (hG : ∀ a ∈ A, a ⊆ G) (hA : ∀ a ∈ A, ∀ b ∈ A, a ⊆ b → a = b) :
    #A ≤ (#G).choose (#G / 2) := by
  set φ : Finset (Fin n) → Finset G := fun a => a.subtype (· ∈ G) with hφ
  have hmem : ∀ (a : Finset (Fin n)) (x : G), x ∈ φ a ↔ (x : Fin n) ∈ a := fun a x => by
    simp [hφ]
  have hsub : ∀ a b : Finset (Fin n), a ⊆ G → φ a ⊆ φ b → a ⊆ b := by
    intro a b ha h x hx
    exact (hmem b ⟨x, ha hx⟩).1 (h ((hmem a ⟨x, ha hx⟩).2 hx))
  have hinj : Set.InjOn φ (A : Set (Finset (Fin n))) := by
    intro a ha b hb h
    exact hA a ha b hb (hsub a b (hG a ha) h.subset)
  have hanti : IsAntichain (· ⊆ ·) ((A.image φ : Finset (Finset G)) : Set (Finset G)) := by
    intro a' ha' b' hb' hne hle
    obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 ha')
    obtain ⟨b, hb, rfl⟩ := mem_image.1 (mem_coe.1 hb')
    exact hne (congrArg φ (hA a ha b hb (hsub a b (hG a ha) hle)))
  have h := hanti.sperner
  rw [card_image_of_injOn hinj, Fintype.card_coe] at h
  exact h

/-- The set of coordinates in `G` at which `x` agrees with `s`. -/
def agree (G : Finset (Fin n)) (s x : Cube n) : Finset (Fin n) := G.filter fun j => x j = s j

theorem mem_agree {G : Finset (Fin n)} {s x : Cube n} {j : Fin n} :
    j ∈ agree G s x ↔ j ∈ G ∧ x j = s j := by
  simp [agree]

/-- The number of points with prescribed coordinates in `G`. -/
theorem card_agree_le (G a : Finset (Fin n)) (s : Cube n) (D : Finset (Cube n)) :
    #{x ∈ D | agree G s x = a} ≤ 2 ^ (n - #G) := by
  have h1 : {x ∈ D | agree G s x = a} ⊆
      Fintype.piFinset fun j => if j ∈ G then {if j ∈ a then s j else !(s j)} else univ := by
    intro x hx
    obtain ⟨-, rfl⟩ := mem_filter.1 hx
    rw [Fintype.mem_piFinset]
    intro j
    by_cases hj : j ∈ G
    · rw [if_pos hj, mem_singleton]
      by_cases hs : x j = s j
      · rw [if_pos (mem_agree.2 ⟨hj, hs⟩)]
        exact hs
      · rw [if_neg fun h => hs (mem_agree.1 h).2]
        revert hs
        rcases x j with _ | _ <;> rcases s j with _ | _ <;> simp
    · rw [if_neg hj]
      exact mem_univ _
  refine (card_le_card h1).trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  have h2 : ∀ j : Fin n, #(if j ∈ G then ({if j ∈ a then s j else !(s j)} : Finset Bool)
      else univ) = if j ∈ G then 1 else 2 := by
    intro j
    split_ifs <;> simp
  rw [prod_congr rfl fun j _ => h2 j, prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  have e : (univ.filter fun j => j ∉ G) = Gᶜ := by
    ext j
    simp
  rw [e, card_compl, Fintype.card_fin]

/-- Anticoncentration on a cube of fair bits. -/
theorem sum_fair_le (G : Finset (Fin n)) (s : Cube n) (d : Cube n → ℝ)
    (hd : ∀ x, d x = 0 ∨ d x = 1)
    (hanti : ∀ x x', d x = 1 → d x' = 1 → agree G s x ⊆ agree G s x' →
      agree G s x = agree G s x') :
    ∑ x : Cube n, d x ≤ 2 ^ n * (1 / √((#G : ℝ) + 1)) := by
  classical
  set D : Finset (Cube n) := univ.filter fun x => d x = 1 with hD
  have h1 : ∑ x : Cube n, d x = #D := by
    have e : ∀ x, d x = if d x = 1 then (1 : ℝ) else 0 := by
      intro x
      rcases hd x with h | h <;> rw [h] <;> norm_num
    rw [sum_congr rfl fun x _ => e x, sum_boole]
  have h2 : #D ≤ 2 ^ (n - #G) * #(D.image (agree G s)) :=
    card_le_mul_card_image D _ fun a _ => card_agree_le G a s D
  have h3 : #(D.image (agree G s)) ≤ (#G).choose (#G / 2) := by
    refine sperner_powerset G _ ?_ ?_
    · intro a ha
      obtain ⟨x, -, rfl⟩ := mem_image.1 ha
      exact filter_subset _ _
    · intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      obtain ⟨x', hx', rfl⟩ := mem_image.1 hb
      exact hanti x x' (mem_filter.1 hx).2 (mem_filter.1 hx').2 hab
  have hGn : #G ≤ n := by simpa using card_le_univ G
  have h4 : (#D : ℝ) ≤ 2 ^ (n - #G) * ((#G).choose (#G / 2) : ℕ) := by
    exact_mod_cast h2.trans (Nat.mul_le_mul_left _ h3)
  have h5 := choose_half_le #G
  rw [h1]
  calc (#D : ℝ) ≤ 2 ^ (n - #G) * ((#G).choose (#G / 2) : ℕ) := h4
    _ ≤ 2 ^ (n - #G) * (2 ^ #G * (1 / √((#G : ℝ) + 1))) := by gcongr
    _ = 2 ^ n * (1 / √((#G : ℝ) + 1)) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hGn]

/-! ### The number of fair bits -/

/-- The number of `true` bits. -/
def trues (y : Cube n) : ℕ := #(univ.filter fun j => y j = true)

theorem trues_update_false (y : Cube n) (j : Fin n) (hj : y j = true) :
    trues (Function.update y j false) + 1 = trues y := by
  have e : (univ.filter fun i => Function.update y j false i = true) =
      (univ.filter fun i => y i = true).erase j := by
    ext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]
  rw [trues, e, card_erase_of_mem (mem_filter.2 ⟨mem_univ j, hj⟩), trues]
  have : 0 < #(univ.filter fun i => y i = true) := card_pos.2 ⟨j, mem_filter.2 ⟨mem_univ j, hj⟩⟩
  omega

theorem trues_update_true (y : Cube n) (j : Fin n) :
    trues (Function.update y j true) = trues (Function.update y j false) + 1 := by
  have h := trues_update_false (Function.update y j true) j (Function.update_self _ _ _)
  rw [Function.update_idem] at h
  exact h.symm

theorem mu_nonneg {β : Fin n → ℝ} (hβ : ∀ j, 0 ≤ β j ∧ β j ≤ 1) (y : Cube n) : 0 ≤ mu β y := by
  refine prod_nonneg fun j _ => ?_
  rw [bitProb]
  split_ifs
  · exact (hβ j).1
  · linarith [(hβ j).2]

theorem expect_le {β : Fin n → ℝ} (hβ : ∀ j, 0 ≤ β j ∧ β j ≤ 1) {f g : Cube n → ℝ}
    (h : ∀ y, f y ≤ g y) : expect β f ≤ expect β g :=
  sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (mu_nonneg hβ y)

/-- `E 1 / (F + 1) ≤ 1 / ∑ β_j` for the number `F` of `true` bits. -/
theorem expect_inv_trues {β : Fin n → ℝ} (hβ : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    (∑ j, β j) * expect β (fun y => 1 / ((trues y : ℝ) + 1)) ≤ 1 := by
  have h1 : ∀ j, β j * expect β (fun y => 1 / ((trues y : ℝ) + 1)) ≤
      expect β fun y => if y j = true then 1 / (trues y : ℝ) else 0 := by
    intro j
    have h2 : expect β (fun y => if y j = true then 1 / (trues y : ℝ) else 0) =
        β j * expect β fun y => 1 / ((trues (Function.update y j false) : ℝ) + 1) := by
      rw [expect_update j, ← expect_smul]
      congr 1
      funext y
      rw [Function.update_self, Function.update_self, if_pos rfl, if_neg Bool.false_ne_true,
        trues_update_true, mul_zero, add_zero]
      push_cast
      rfl
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ (hβ j).1
    rw [expect_update j fun y => 1 / ((trues y : ℝ) + 1)]
    refine expect_le hβ fun y => ?_
    rw [trues_update_true]
    push_cast
    have h3 : (1 : ℝ) / (trues (Function.update y j false) + 1 + 1) ≤
        1 / (trues (Function.update y j false) + 1) := by
      gcongr
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (hβ j).1
    linarith
  rw [sum_mul]
  refine (sum_le_sum fun j _ => h1 j).trans ?_
  rw [← expect_sum]
  have h5 := expect_le hβ (f := fun y => ∑ j, if y j = true then 1 / (trues y : ℝ) else 0)
    (g := fun _ => 1) fun y => by
      rw [← sum_filter, sum_const, nsmul_eq_mul, ← trues, mul_one_div]
      exact div_self_le_one _
  rwa [expect_const] at h5

/-- `E 1 / √(F + 1) ≤ 1 / √(∑ β_j)`. -/
theorem expect_inv_sqrt_trues {β : Fin n → ℝ} (hβ : ∀ j, 0 ≤ β j ∧ β j ≤ 1)
    (hpos : 0 < ∑ j, β j) :
    expect β (fun y => 1 / √((trues y : ℝ) + 1)) ≤ 1 / √(∑ j, β j) := by
  set m := ∑ j, β j with hm
  have hs : 0 < √m := Real.sqrt_pos.2 hpos
  have hss : √m * √m = m := Real.mul_self_sqrt hpos.le
  have h1 : ∀ y : Cube n, 1 / √((trues y : ℝ) + 1) ≤
      √m / 2 * (1 / ((trues y : ℝ) + 1)) + 1 / (2 * √m) := by
    intro y
    set t := √((trues y : ℝ) + 1) with ht
    have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
    have htt : t * t = (trues y : ℝ) + 1 := Real.mul_self_sqrt (by positivity)
    rw [← htt]
    have e : √m / 2 * (1 / (t * t)) + 1 / (2 * √m) - 1 / t = (√m / t - 1) ^ 2 / (2 * √m) := by
      field_simp
      ring
    have h2 : 0 ≤ (√m / t - 1) ^ 2 / (2 * √m) := by positivity
    linarith
  have h2 := expect_le hβ h1
  rw [expect_add, expect_smul, expect_const] at h2
  have h3 := expect_inv_trues hβ
  rw [← hm] at h3
  have h4 : √m / 2 * expect β (fun y => 1 / ((trues y : ℝ) + 1)) ≤ 1 / (2 * √m) := by
    rw [le_div_iff₀ (by positivity)]
    calc √m / 2 * expect β (fun y => 1 / ((trues y : ℝ) + 1)) * (2 * √m)
        = √m * √m * expect β fun y => 1 / ((trues y : ℝ) + 1) := by ring
      _ ≤ 1 := by rw [hss]; exact h3
  have e : 1 / √m = 1 / (2 * √m) + 1 / (2 * √m) := by field_simp; ring
  linarith

/-- Anticoncentration for products of measures with a fair part. -/
theorem sum_prod_le {β : Fin n → ℝ} (hβ : ∀ j, 0 ≤ β j ∧ β j ≤ 1) (hpos : 0 < ∑ j, β j)
    (h : Fin n → Bool → ℝ) (hfair : ∀ j b, β j / 2 ≤ h j b) (hone : ∀ j, h j true + h j false = 1)
    (s : Cube n) (d : Cube n → ℝ) (hd : ∀ x, d x = 0 ∨ d x = 1)
    (hanti : ∀ (G : Finset (Fin n)), (∀ j ∈ G, β j ≠ 0) → ∀ z x x' : Cube n,
      d (G.piecewise x z) = 1 → d (G.piecewise x' z) = 1 → agree G s x ⊆ agree G s x' →
        agree G s x = agree G s x') :
    ∑ y, (∏ j, h j (y j)) * d y ≤ 1 / √(∑ j, β j) := by
  classical
  have hd0 : ∀ x, 0 ≤ d x := fun x => by rcases hd x with h | h <;> rw [h]; exact zero_le_one
  set r : Fin n → Bool → ℝ := fun j b => h j b - β j / 2 with hr
  have hr0 : ∀ j b, 0 ≤ r j b := fun j b => by have := hfair j b; simp only [hr]; linarith
  set ψ : Cube n → Cube n → ℝ := fun b y => ∏ j, if b j = true then β j / 2 else r j (y j) with hψ
  have hψ0 : ∀ b y, 0 ≤ ψ b y := fun b y => prod_nonneg fun j _ => by
    split_ifs
    · have := (hβ j).1; linarith
    · exact hr0 _ _
  have hexp : ∀ y : Cube n, ∏ j, h j (y j) = ∑ b, ψ b y := by
    intro y
    rw [hψ, sum_prod_cube fun j b => if b = true then β j / 2 else r j (y j)]
    refine prod_congr rfl fun j _ => ?_
    simp [hr]
  have hsum : ∀ b : Cube n, ∑ y, ψ b y = mu β b := by
    intro b
    rw [hψ, sum_prod_cube fun j c => if b j = true then β j / 2 else r j c, mu]
    refine prod_congr rfl fun j _ => ?_
    have h1 := hone j
    rcases hb : b j with _ | _
    · simp only [bitProb, Bool.false_eq_true, if_false, hr]
      linarith
    · simp only [bitProb, if_true]
      ring
  have hterm : ∀ b : Cube n, ∑ y, ψ b y * d y ≤ mu β b * (1 / √((trues b : ℝ) + 1)) := by
    intro b
    set G := univ.filter fun j => b j = true with hG
    by_cases hGβ : ∀ j ∈ G, β j ≠ 0
    · have h1 : (2 : ℝ) ^ n * ∑ y, ψ b y * d y =
          ∑ z, ψ b z * ∑ x, d (G.piecewise x z) := by
        have e1 : (2 : ℝ) ^ n * ∑ y, ψ b y * d y = ∑ z, ∑ _x : Cube n, ψ b z * d z := by
          simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul]
          rw [mul_sum]
          push_cast
          rfl
        rw [e1, sum_exchange G fun z _ => ψ b z * d z]
        refine sum_congr rfl fun z _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        congr 1
        rw [hψ]
        refine prod_congr rfl fun j _ => ?_
        by_cases hj : b j = true
        · rw [if_pos hj, if_pos hj]
        · rw [if_neg hj, if_neg hj, piecewise_eq_of_notMem]
          rw [hG]
          simp [hj]
      have h2 : ∀ z, ∑ x, d (G.piecewise x z) ≤ 2 ^ n * (1 / √((trues b : ℝ) + 1)) := fun z =>
        sum_fair_le G s (fun x => d (G.piecewise x z)) (fun x => hd _) (hanti G hGβ z)
      have h3 : (2 : ℝ) ^ n * ∑ y, ψ b y * d y ≤
          2 ^ n * (mu β b * (1 / √((trues b : ℝ) + 1))) := by
        rw [h1, ← hsum, sum_mul, mul_sum]
        refine sum_le_sum fun z _ => ?_
        calc ψ b z * ∑ x, d (G.piecewise x z) ≤ ψ b z * (2 ^ n * (1 / √((trues b : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left (h2 z) (hψ0 _ _)
          _ = 2 ^ n * (ψ b z * (1 / √((trues b : ℝ) + 1))) := by ring
      exact le_of_mul_le_mul_left h3 (by positivity)
    · push Not at hGβ
      obtain ⟨j, hj, hβj⟩ := hGβ
      have hz : ∀ y, ψ b y = 0 := fun y => by
        rw [hψ]
        refine prod_eq_zero (mem_univ j) ?_
        rw [if_pos (mem_filter.1 hj).2, hβj, zero_div]
      simp only [hz, zero_mul, sum_const_zero]
      exact mul_nonneg (mu_nonneg hβ b) (by positivity)
  calc ∑ y, (∏ j, h j (y j)) * d y = ∑ b, ∑ y, ψ b y * d y := by
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [hexp, sum_mul]
    _ ≤ ∑ b, mu β b * (1 / √((trues b : ℝ) + 1)) := sum_le_sum fun b _ => hterm b
    _ ≤ 1 / √(∑ j, β j) := expect_inv_sqrt_trues hβ hpos

end ThresholdEntropy
