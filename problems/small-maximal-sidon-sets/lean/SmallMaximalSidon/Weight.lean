import SmallMaximalSidon.Cover
import SmallMaximalSidon.Code

set_option autoImplicit false

namespace SmallMaximalSidon

theorem five_points {V : Type*} [AddCommGroup V] {A : Finset V} (l : List V)
    (hn : l.Nodup) (h5 : l.length = 5) (ha : ∀ x ∈ l, x ∈ A) (h0 : (0 : V) ∉ l)
    (hs : l.sum = 0) :
    ∃ T : Finset V, T ⊆ A ∧ (0 : V) ∉ T ∧ T.card = 5 ∧ ∑ x ∈ T, x = 0 := by
  classical
  refine ⟨l.toFinset, fun x hx => ha x (List.mem_toFinset.1 hx),
    fun h => h0 (List.mem_toFinset.1 h), by rw [List.toFinset_card_of_nodup hn, h5], ?_⟩
  rw [List.sum_toFinset _ hn, List.map_id', hs]

variable {F : Type*} [Field F] [CharP F 2]

/-- Five points of the three curves with vanishing sum, for equal labels. -/
theorem five_mixed (hcube : Function.Surjective fun x : F => x ^ 3)
    (hroot : ∀ s : F, s ^ 2 + s + 1 ≠ 0) {t : F} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    ∃ p q : F, p ≠ 0 ∧ q ≠ 0 ∧ p + q ≠ 0 ∧ p ≠ 1 ∧ q ≠ 1 ∧ p + q ≠ 1 ∧
      p * q * (p + q) = 1 := by
  have ht : t * (t + 1) ≠ 0 := mul_ne_zero h0 fun h => h1 (by grind)
  obtain ⟨q, hq⟩ := hcube (1 / (t * (t + 1)))
  have hq' : q ^ 3 * (t * (t + 1)) = 1 := by
    have : q ^ 3 = 1 / (t * (t + 1)) := hq
    rw [this, one_div_mul_cancel ht]
  have hprod : t * q * q * (t * q + q) = 1 := by grind
  have hne : ∀ p q : F, p * q * (p + q) = 1 → p ≠ 1 := by
    rintro p q h rfl
    exact hroot q (by grind)
  have h2 : q ≠ 0 := by
    rintro rfl
    grind
  have h3 : t * q ≠ 0 := mul_ne_zero h0 h2
  have h4 : t * q + q ≠ 0 := by
    intro h
    rw [h] at hprod
    grind
  refine ⟨t * q, q, h3, h2, h4, hne _ _ hprod, hne q (t * q) (by grind), ?_, hprod⟩
  exact hne (t * q + q) q (by grind)

/-- Five distinct nonzero elements with vanishing sum and vanishing sum of cubes. -/
theorem five_single [Finite F] (hcube : Function.Surjective fun x : F => x ^ 3)
    (hcard : 8 < Nat.card F) :
    ∃ l : List F, l.Nodup ∧ l.length = 5 ∧ (0 : F) ∉ l ∧ l.sum = 0 ∧
      (l.map fun x => x ^ 3).sum = 0 := by
  classical
  have := Fintype.ofFinite F
  have two := two_zero (F := F)
  rw [Nat.card_eq_fintype_card] at hcard
  have havoid : ∀ S : Finset F, S.card ≤ 8 → ∃ t, t ∉ S := fun S hS => by
    by_contra hno
    push Not at hno
    have : Fintype.card F ≤ S.card := Finset.card_le_card fun x _ => hno x
    omega
  obtain ⟨b, hb⟩ := havoid {0, 1} (Finset.card_le_two.trans (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  obtain ⟨hb0, hb1⟩ := hb
  have hu : b + 1 ≠ 0 := fun h => hb1 (by grind)
  obtain ⟨t, ht⟩ := havoid {0, 1, b, b + 1, 1 / b, 1 / (b + 1), b / (b + 1), (b + 1) / b}
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_six))))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := ht
  have h4' : b * t + 1 ≠ 0 := fun h => h4 (by rw [eq_div_iff hb0]; grind)
  have h5' : (b + 1) * t + 1 ≠ 0 := fun h => h5 (by rw [eq_div_iff hu]; grind)
  have h6' : (b + 1) * t + b ≠ 0 := fun h => h6 (by rw [eq_div_iff hu]; grind)
  have h7' : b * t + (b + 1) ≠ 0 := fun h => h7 (by rw [eq_div_iff hb0]; grind)
  have h2' : t + b ≠ 0 := fun h => h2 (by grind)
  have h3' : t + (b + 1) ≠ 0 := fun h => h3 (by grind)
  have ht1 : t + 1 ≠ 0 := fun h => h1 (by grind)
  have ht' : t * (t + 1) ≠ 0 := mul_ne_zero h0 ht1
  obtain ⟨q, hq⟩ := hcube (b * (b + 1) / (t * (t + 1)))
  have hq' : q ^ 3 * (t * (t + 1)) = b * (b + 1) := by
    have : q ^ 3 = b * (b + 1) / (t * (t + 1)) := hq
    rw [this, div_mul_cancel₀ _ ht']
  have hq0 : q ≠ 0 := by
    rintro rfl
    have : b * (b + 1) = 0 := by rw [← hq']; ring
    exact mul_ne_zero hb0 hu this
  have hp0 : t * q ≠ 0 := mul_ne_zero h0 hq0
  have hpq0 : (t + 1) * q ≠ 0 := mul_ne_zero ht1 hq0
  have a1 : q ≠ 1 := by
    intro h
    have hk : t * (t + 1) = b * (b + 1) := by rw [← hq', h]; ring
    refine mul_ne_zero h2' h3' ?_
    linear_combination hk + (b * t + b ^ 2 + b) * two
  have a2 : q ≠ b := by
    intro h
    have hk : b ^ 3 * (t * (t + 1)) = b * (b + 1) := by rw [← hq', h]
    refine mul_ne_zero hb0 (mul_ne_zero h4' h7') ?_
    linear_combination hk + (b ^ 2 * t + b ^ 2 + b) * two
  have a3 : q ≠ b + 1 := by
    intro h
    have hk : (b + 1) ^ 3 * (t * (t + 1)) = b * (b + 1) := by rw [← hq', h]
    refine mul_ne_zero hu (mul_ne_zero h5' h6') ?_
    linear_combination hk + (b ^ 2 + b) * two
  have a4 : t * q ≠ 1 := by
    intro h
    have hk : b * (b + 1) * t ^ 2 = t + 1 := by
      linear_combination (-t ^ 2) * hq' + (t + 1) * ((t * q) ^ 2 + t * q + 1) * h
    refine mul_ne_zero h4' h5' ?_
    linear_combination hk + (b * t + t + 1) * two
  have a5 : t * q ≠ b := by
    intro h
    have hk : b ^ 3 * (t + 1) = b * (b + 1) * t ^ 2 := by
      linear_combination t ^ 2 * hq' - (t + 1) * ((t * q) ^ 2 + t * q * b + b ^ 2) * h
    refine mul_ne_zero hb0 (mul_ne_zero h2' h6') ?_
    linear_combination hk + (b * (b + 1) * t ^ 2 + b ^ 2 * t) * two
  have a6 : t * q ≠ b + 1 := by
    intro h
    have hk : (b + 1) ^ 3 * (t + 1) = b * (b + 1) * t ^ 2 := by
      linear_combination t ^ 2 * hq' -
        (t + 1) * ((t * q) ^ 2 + t * q * (b + 1) + (b + 1) ^ 2) * h
    refine mul_ne_zero hu (mul_ne_zero h3' h7') ?_
    linear_combination hk + b * (b + 1) * t ^ 2 * two
  have a7 : (t + 1) * q ≠ 1 := by
    intro h
    have hk : t = b * (b + 1) * (t + 1) ^ 2 := by
      linear_combination (t + 1) ^ 2 * hq' -
        t * (((t + 1) * q) ^ 2 + (t + 1) * q + 1) * h
    refine mul_ne_zero h6' h7' ?_
    linear_combination (-1 : F) * hk + t * two
  have a8 : (t + 1) * q ≠ b := by
    intro h
    have hk : b ^ 3 * t = b * (b + 1) * (t + 1) ^ 2 := by
      linear_combination (t + 1) ^ 2 * hq' -
        t * (((t + 1) * q) ^ 2 + (t + 1) * q * b + b ^ 2) * h
    refine mul_ne_zero hb0 (mul_ne_zero h3' h5') ?_
    linear_combination (-1 : F) * hk + b ^ 3 * t * two
  have a9 : (t + 1) * q ≠ b + 1 := by
    intro h
    have hk : (b + 1) ^ 3 * t = b * (b + 1) * (t + 1) ^ 2 := by
      linear_combination (t + 1) ^ 2 * hq' -
        t * (((t + 1) * q) ^ 2 + (t + 1) * q * (b + 1) + (b + 1) ^ 2) * h
    refine mul_ne_zero hu (mul_ne_zero h2' h4') ?_
    linear_combination (-1 : F) * hk + (b + 1) * t * (1 + b ^ 2) * two
  clear h2 h3 h4 h5 h6 h7 h4' h5' h6' h7' h2' h3' ht1 ht' hcube havoid hcard
  refine ⟨[1, b, b + 1 + q, b + 1 + t * q, b + 1 + (t + 1) * q], ?_, rfl, ?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> clear hq' hq <;> grind
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> clear hq' hq <;> grind
  · simp only [List.sum_cons, List.sum_nil]
    clear hq' hq
    grind
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    linear_combination 3 * hq' + (6 * b * (b + 1) + 2 + 2 * b ^ 3 +
      3 * (b + 1) ^ 2 * ((t + 1) * q) + 3 * (b + 1) * (q ^ 2 + (t * q) ^ 2 + t * q * q) +
      q ^ 3 + (t * q) ^ 3) * two

omit [CharP F 2] in
/-- The sum of points of the first curve with label zero. -/
theorem sum_map_p₁ {L : Type*} [AddCommGroup L] (l : List F) :
    (l.map (p₁ (0 : L))).sum = (0, l.sum, 0, (l.map fun x => x ^ 3).sum) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, p₁]

end SmallMaximalSidon
