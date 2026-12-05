import HarmonicComparable.Main

set_option autoImplicit false

/-!
# Localization of the solutions of `erdos_288`

`localization K`: all but finitely many solutions of `erdos_288` are disjoint pairs, lower interval
`L = [c, d]`, upper interval `T = [a, B]`, with `d < a`, `2 c ≤ d`, `2 (B - a + 1) < d`,
`d^K < B` and `0 < m - H(c, d)`, `(m - H(c, d)) d^(K - 1) < 1`, where `m` is the integral value of
the sum (for `K ≥ 1` the last condition reads `0 < m - H(c, d) < d^(1 - K)`).

Proof. Intersecting pairs: `two_finite`. Disjoint pairs with `d ≥ D`: `large_form` gives
`2c ≤ d`, `2 (B + 1 - a) < d`, `d^K < B`; then `m - H(L) = H(T) ≤ (B + 1 - a)/a < d^(1-K)`.
Disjoint pairs with `d < D`: for each of the finitely many `L` the positive number
`δ = ⌊H(L)⌋ + 1 - H(L)` is at most `H(T)`, and `R H(T) < 4` once `R (2 R R!) ≤ B` (`tail_lt`);
with `R δ > 4` this bounds `B`.
-/

namespace HarmonicComparable

open Finset

/-- The pairs of the set of `erdos_288` of the localized form. -/
def LocalForm (K : ℕ) (I : Fin 2 → ℕ+ × ℕ+) : Prop :=
  ∃ i i' : Fin 2, i ≠ i' ∧ ((I i).2 : ℕ) < (I i').1 ∧ 2 * ((I i).1 : ℕ) ≤ (I i).2 ∧
    2 * (((I i').2 : ℕ) - (I i').1 + 1) < (I i).2 ∧ ((I i).2 : ℕ) ^ K < (I i').2 ∧
    ∃ m : ℕ+, (∑ j : Fin 2, ∑ nⱼ ∈ Set.Icc (I j).1 (I j).2, (nⱼ⁻¹ : ℚ)) = m ∧
      0 < (m : ℚ) - ∑ nⱼ ∈ Set.Icc (I i).1 (I i).2, (nⱼ⁻¹ : ℚ) ∧
      ((m : ℚ) - ∑ nⱼ ∈ Set.Icc (I i).1 (I i).2, (nⱼ⁻¹ : ℚ)) * ((I i).2 : ℚ) ^ (K - 1) < 1

/-- For a fixed lower interval, the upper right end of a disjoint pair with an integral sum is
bounded. -/
theorem upper_bounded (c d : ℕ) : ∃ R : ℕ, ∀ a B : ℕ, 1 ≤ c → c ≤ d → d < a → a ≤ B →
    R * (2 * R * R.factorial) ≤ B →
    (∃ z : ℤ, (∑ n ∈ Finset.Icc c d, (1 : ℚ) / n)
      + (∑ n ∈ Finset.Icc a B, (1 : ℚ) / n) = z) → False := by
  set HL : ℝ := ∑ n ∈ Finset.Icc c d, (1 : ℝ) / n with hHL
  set δ : ℝ := (⌊HL⌋ : ℝ) + 1 - HL with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith [Int.lt_floor_add_one HL]
  obtain ⟨R0, hR0⟩ := exists_nat_gt (4 / δ)
  refine ⟨R0 + 4, fun a B hc1 hcd hda haB hB hz => ?_⟩
  have htail := tail_lt c d a B (R0 + 4) hc1 hcd hda haB (by omega) hB hz
  obtain ⟨z, hz⟩ := hz
  have hzR : HL + (∑ n ∈ Finset.Icc a B, (1 : ℝ) / n) = z := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hz
    push_cast at this
    exact this
  have hTpos : (0 : ℝ) < ∑ n ∈ Finset.Icc a B, (1 : ℝ) / n := by
    refine Finset.sum_pos (fun n hn => ?_) ⟨a, Finset.mem_Icc.2 ⟨le_rfl, haB⟩⟩
    have := (Finset.mem_Icc.1 hn).1
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hfl : ⌊HL⌋ < z := by
    rw [Int.floor_lt]
    linarith
  have hfl' : (⌊HL⌋ : ℝ) + 1 ≤ z := by exact_mod_cast hfl
  have hTδ : δ ≤ ∑ n ∈ Finset.Icc a B, (1 : ℝ) / n := by rw [hδ]; linarith
  have hRδ : 4 < ((R0 + 4 : ℕ) : ℝ) * δ := by
    rw [div_lt_iff₀ hδ0] at hR0
    push_cast
    nlinarith
  have := mul_le_mul_of_nonneg_left hTδ (by positivity : (0 : ℝ) ≤ ((R0 + 4 : ℕ) : ℝ))
  linarith

/-- A uniform bound for the upper right ends of the disjoint pairs with `d < D`. -/
theorem small_bound (D : ℕ) : ∃ N : ℕ, ∀ c d a B : ℕ, 1 ≤ c → c ≤ d → d < a → a ≤ B →
    d < D → (∃ z : ℤ, (∑ n ∈ Finset.Icc c d, (1 : ℚ) / n)
      + (∑ n ∈ Finset.Icc a B, (1 : ℚ) / n) = z) → B < N := by
  choose R hR using upper_bounded
  refine ⟨(Finset.range D ×ˢ Finset.range D).sup (fun p => R p.1 p.2 * (2 * R p.1 p.2 *
    (R p.1 p.2).factorial)), fun c d a B hc1 hcd hda haB hdD hz => ?_⟩
  by_contra hge
  push Not at hge
  have hmem : (c, d) ∈ Finset.range D ×ˢ Finset.range D :=
    Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 hdD⟩
  have hle := Finset.le_sup (f := fun p : ℕ × ℕ => R p.1 p.2 * (2 * R p.1 p.2 *
    (R p.1 p.2).factorial)) hmem
  exact hR c d a B hc1 hcd hda haB (hle.trans hge) hz

/-- The upper sum of a large disjoint pair is below `d^(1 - K)`. -/
theorem tail_scaled (K d a B : ℕ) (hda : d < a) (haB : a ≤ B) (hk : 2 * (B + 1 - a) < d)
    (hB : d ^ K < B) :
    (∑ n ∈ Finset.Icc a B, (1 : ℚ) / n) * (d : ℚ) ^ (K - 1) < 1 := by
  have ha : 1 ≤ a := by omega
  have haQ : (0 : ℚ) < a := by exact_mod_cast ha
  have hs : ∑ n ∈ Finset.Icc a B, (1 : ℚ) / n ≤ ((B + 1 - a : ℕ) : ℚ) / a := by
    calc ∑ n ∈ Finset.Icc a B, (1 : ℚ) / n ≤ ∑ _n ∈ Finset.Icc a B, (1 : ℚ) / a :=
          Finset.sum_le_sum fun n hn =>
            one_div_le_one_div_of_le haQ (by exact_mod_cast (Finset.mem_Icc.1 hn).1)
      _ = ((B + 1 - a : ℕ) : ℚ) / a := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one_div]
  -- `(B + 1 - a) d^(K-1) < a`
  have hkey : (B + 1 - a) * d ^ (K - 1) < a := by
    set P := d ^ (K - 1) with hP
    set k := B + 1 - a with hk'
    rcases Nat.eq_zero_or_pos K with hK0 | hK1
    · rw [hK0] at hP hB
      simp only [Nat.zero_sub, pow_zero] at hP hB
      rw [hP]
      omega
    · have hdK : d ^ K = d * P := by
        rw [hP, ← pow_succ', Nat.sub_add_cancel hK1]
      rw [hdK] at hB
      have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
      have h1 : 2 * (k * P) < d * P := by
        rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hk (by omega)
      have h2 : 2 * k < d * P := lt_of_lt_of_le hk (Nat.le_mul_of_pos_right d hP1)
      omega
  have hkeyQ : ((B + 1 - a : ℕ) : ℚ) * (d : ℚ) ^ (K - 1) < a := by exact_mod_cast hkey
  have hnn : (0 : ℚ) ≤ (d : ℚ) ^ (K - 1) := by positivity
  calc (∑ n ∈ Finset.Icc a B, (1 : ℚ) / n) * (d : ℚ) ^ (K - 1)
      ≤ (((B + 1 - a : ℕ) : ℚ) / a) * (d : ℚ) ^ (K - 1) := by gcongr
    _ = (((B + 1 - a : ℕ) : ℚ) * (d : ℚ) ^ (K - 1)) / a := by ring
    _ < 1 := by rw [div_lt_one haQ]; exact hkeyQ

/-- One orientation: a disjoint pair is of the localized form or has bounded ends. -/
theorem local_or_bound (K D N : ℕ)
    (hlarge : ∀ c d a B : ℕ, 1 ≤ c → c ≤ d → d < a → a ≤ B → D ≤ d →
      (∃ z : ℤ, (∑ n ∈ Finset.Icc c d, (1 : ℚ) / n)
        + (∑ n ∈ Finset.Icc a B, (1 : ℚ) / n) = z) → 2 * c ≤ d ∧ 2 * (B + 1 - a) < d ∧ d ^ K < B)
    (hsmall : ∀ c d a B : ℕ, 1 ≤ c → c ≤ d → d < a → a ≤ B → d < D →
      (∃ z : ℤ, (∑ n ∈ Finset.Icc c d, (1 : ℚ) / n)
        + (∑ n ∈ Finset.Icc a B, (1 : ℚ) / n) = z) → B < N)
    (c d a B : ℕ) (hc1 : 1 ≤ c) (hcd : c ≤ d) (hda : d < a) (haB : a ≤ B) (m : ℕ)
    (hm : (∑ n ∈ Finset.Icc c d, (1 : ℚ) / n) + (∑ n ∈ Finset.Icc a B, (1 : ℚ) / n) = m) :
    (d < D ∧ B < N) ∨ (2 * c ≤ d ∧ 2 * (B - a + 1) < d ∧ d ^ K < B ∧
      0 < (m : ℚ) - ∑ n ∈ Finset.Icc c d, (1 : ℚ) / n ∧
      ((m : ℚ) - ∑ n ∈ Finset.Icc c d, (1 : ℚ) / n) * (d : ℚ) ^ (K - 1) < 1) := by
  have hz : ∃ z : ℤ, (∑ n ∈ Finset.Icc c d, (1 : ℚ) / n)
      + (∑ n ∈ Finset.Icc a B, (1 : ℚ) / n) = z := ⟨m, by rw [hm]; simp⟩
  by_cases hdD : d < D
  · exact Or.inl ⟨hdD, hsmall c d a B hc1 hcd hda haB hdD hz⟩
  push Not at hdD
  obtain ⟨h1, h2, h3⟩ := hlarge c d a B hc1 hcd hda haB hdD hz
  have hT : (m : ℚ) - ∑ n ∈ Finset.Icc c d, (1 : ℚ) / n = ∑ n ∈ Finset.Icc a B, (1 : ℚ) / n := by
    rw [← hm]; ring
  have hTpos : (0 : ℚ) < ∑ n ∈ Finset.Icc a B, (1 : ℚ) / n := by
    refine Finset.sum_pos (fun n hn => ?_) ⟨a, Finset.mem_Icc.2 ⟨le_rfl, haB⟩⟩
    have := (Finset.mem_Icc.1 hn).1
    have : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  refine Or.inr ⟨h1, by omega, h3, by rw [hT]; exact hTpos, ?_⟩
  rw [hT]
  exact tail_scaled K d a B hda haB h2 h3

/-- **Localization.** For every `K`, all but finitely many solutions of `erdos_288` are of the
localized form. -/
theorem localization (K : ℕ) : Set.Finite { I : Fin 2 → ℕ+ × ℕ+ |
    (∀ j, (I j).1 ≤ (I j).2 ∧
      ∃ n : ℕ+, (∑ j : Fin 2, ∑ nⱼ ∈ Set.Icc (I j).1 (I j).2, (nⱼ⁻¹ : ℚ)) = n) ∧
    ¬ LocalForm K I } := by
  obtain ⟨D, hlarge⟩ := large_form K
  obtain ⟨N, hsmall⟩ := small_bound D
  have hbox : Set.Finite (Set.univ.pi fun _ : Fin 2 =>
      Set.Iic (Nat.succPNat (D + N), Nat.succPNat (D + N))) :=
    Set.Finite.pi fun _ => Set.finite_Iic _
  refine (two_finite.union hbox).subset ?_
  rintro I ⟨hI, hloc⟩
  by_cases hint : (Set.Icc (I 0).1 (I 0).2 ∩ Set.Icc (I 1).1 (I 1).2).Nonempty
  · exact Or.inl ⟨hI, hint⟩
  refine Or.inr ?_
  obtain ⟨n, hn⟩ := (hI 0).2
  have hn' := hn
  rw [Fin.sum_univ_two, sum_Icc_pnat, sum_Icc_pnat] at hn'
  have h0 := (PNat.coe_le_coe _ _).2 (hI 0).1
  have h1 := (PNat.coe_le_coe _ _).2 (hI 1).1
  have hends : ∀ j, ((I j).2 : ℕ) < D + N := by
    rcases disjoint_or _ _ _ _ (hI 0).1 (hI 1).1 hint with hlt | hlt
    · have hlt' : ((I 0).2 : ℕ) < (I 1).1 := (PNat.coe_lt_coe _ _).2 hlt
      have hm : (∑ m ∈ Finset.Icc ((I 0).1 : ℕ) (I 0).2, (1 : ℚ) / m)
          + (∑ m ∈ Finset.Icc ((I 1).1 : ℕ) (I 1).2, (1 : ℚ) / m) = ((n : ℕ) : ℚ) := by
        rw [hn']
      rcases local_or_bound K D N hlarge hsmall _ _ _ _ (I 0).1.pos h0 hlt' h1 n hm with
        ⟨hd, hB⟩ | ⟨g1, g2, g3, g4, g5⟩
      · intro j; fin_cases j
        · simp only [Fin.zero_eta, Fin.isValue]; omega
        · simp only [Fin.mk_one, Fin.isValue]; omega
      · exfalso
        refine hloc ⟨0, 1, by decide, hlt', g1, g2, g3, n, hn, ?_, ?_⟩
        · rw [sum_Icc_pnat]; simpa using g4
        · rw [sum_Icc_pnat]; simpa using g5
    · have hlt' : ((I 1).2 : ℕ) < (I 0).1 := (PNat.coe_lt_coe _ _).2 hlt
      have hm : (∑ m ∈ Finset.Icc ((I 1).1 : ℕ) (I 1).2, (1 : ℚ) / m)
          + (∑ m ∈ Finset.Icc ((I 0).1 : ℕ) (I 0).2, (1 : ℚ) / m) = ((n : ℕ) : ℚ) := by
        rw [add_comm, hn']
      rcases local_or_bound K D N hlarge hsmall _ _ _ _ (I 1).1.pos h1 hlt' h0 n hm with
        ⟨hd, hB⟩ | ⟨g1, g2, g3, g4, g5⟩
      · intro j; fin_cases j
        · simp only [Fin.zero_eta, Fin.isValue]; omega
        · simp only [Fin.mk_one, Fin.isValue]; omega
      · exfalso
        refine hloc ⟨1, 0, by decide, hlt', g1, g2, g3, n, hn, ?_, ?_⟩
        · rw [sum_Icc_pnat]; simpa using g4
        · rw [sum_Icc_pnat]; simpa using g5
  rw [Set.mem_univ_pi]
  intro j
  have hb := hends j
  have hj := (PNat.coe_le_coe _ _).2 (hI j).1
  rw [Set.mem_Iic, Prod.le_def]
  constructor
  · rw [← PNat.coe_le_coe, Nat.succPNat_coe]
    omega
  · rw [← PNat.coe_le_coe, Nat.succPNat_coe]
    omega

end HarmonicComparable
