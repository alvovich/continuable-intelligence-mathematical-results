import CoprimeDensity.Shearer
import CoprimeDensity.Count
import CoprimeDensity.Small

/-!
# Seven primes

The bound holds for moduli over at most seven primes.
-/

set_option autoImplicit false

open Finset

namespace CoprimeDensity

/-- The first seven primes. -/
def firstPrimes : Fin 7 → ℕ := ![2, 3, 5, 7, 11, 13, 17]

/-- A strictly increasing sequence of primes is at least the sequence of all primes. -/
theorem firstPrimes_le {p : Fin 7 → ℕ} (hmono : StrictMono p) (hp : ∀ k, (p k).Prime) :
    ∀ k, firstPrimes k ≤ p k := by
  have h0 := (hp 0).two_le
  have step : ∀ (i j : Fin 7) (a b : ℕ), i < j → a ≤ p i →
      (∀ n, a < n → n < b → ¬ n.Prime) → b ≤ p j := by
    intro i j a b hij ha hab
    by_contra hlt
    exact hab (p j) (ha.trans_lt (hmono hij)) (not_le.1 hlt) (hp j)
  have h1 : 3 ≤ p 1 := step 0 1 2 3 (by decide) h0 (by intro n h1 h2; omega)
  have h2 : 5 ≤ p 2 := step 1 2 3 5 (by decide) h1 (by
    intro n h1 h2
    interval_cases n
    norm_num)
  have h3 : 7 ≤ p 3 := step 2 3 5 7 (by decide) h2 (by
    intro n h1 h2
    interval_cases n
    norm_num)
  have h4 : 11 ≤ p 4 := step 3 4 7 11 (by decide) h3 (by
    intro n h1 h2
    interval_cases n <;> norm_num)
  have h5 : 13 ≤ p 5 := step 4 5 11 13 (by decide) h4 (by
    intro n h1 h2
    interval_cases n
    norm_num)
  have h6 : 17 ≤ p 6 := step 5 6 13 17 (by decide) h5 (by
    intro n h1 h2
    interval_cases n <;> norm_num)
  intro k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/-- The bound for the weight of a prime. -/
theorem weight_prime_le {p P : ℕ} (hP : 2 ≤ P) (h : P ≤ p) :
    1 / ((p : ℚ) - 1) ≤ 1 / ((P : ℚ) - 1) := by
  have h1 : (2 : ℚ) ≤ P := by exact_mod_cast hP
  have h2 : (P : ℚ) ≤ p := by exact_mod_cast h
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

section Seven

variable {p : Fin 7 → ℕ} {M : Finset ℕ}

theorem sum_le_five (hmono : StrictMono p) (hp : ∀ k, (p k).Prime) (h : Over p M) :
    ∑ m ∈ M, (1 / m : ℚ) ≤ 5 := by
  have hle := firstPrimes_le hmono hp
  have hx : ∀ k, 1 / ((p k : ℚ) - 1) ≤ 1 / ((firstPrimes k : ℚ) - 1) := fun k =>
    weight_prime_le (by fin_cases k <;> decide) (hle k)
  refine (sum_le hmono.injective hp h hx).trans ?_
  rw [Fin.prod_univ_seven]
  have e0 : firstPrimes 0 = 2 := rfl
  have e1 : firstPrimes 1 = 3 := rfl
  have e2 : firstPrimes 2 = 5 := rfl
  have e3 : firstPrimes 3 = 7 := rfl
  have e4 : firstPrimes 4 = 11 := rfl
  have e5 : firstPrimes 5 = 13 := rfl
  have e6 : firstPrimes 6 = 17 := rfl
  rw [e0, e1, e2, e3, e4, e5, e6]
  norm_num

/-- The moduli that are not divisible by the two smallest primes. -/
theorem region_rest (hmono : StrictMono p) (hp : ∀ k, (p k).Prime) (h : Over p M) :
    Region {m ∈ {m ∈ M | ¬ p 0 ∣ m} | ¬ p 1 ∣ m} := by
  have hle := firstPrimes_le hmono hp
  obtain ⟨q, hq⟩ : ∃ q : Fin 5 → ℕ, q = fun k => p (Fin.natAdd 2 k) := ⟨_, rfl⟩
  have hqinj : Function.Injective q := by
    intro a b hab
    rw [hq] at hab
    exact Fin.natAdd_injective 5 2 (hmono.injective hab)
  have hqp : ∀ k, (q k).Prime := fun k => by rw [hq]; exact hp _
  have hover : Over q {m ∈ {m ∈ M | ¬ p 0 ∣ m} | ¬ p 1 ∣ m} := by
    intro m hm
    rw [mem_filter, mem_filter] at hm
    obtain ⟨⟨hmM, h0⟩, h1⟩ := hm
    refine ⟨(h m hmM).1, fun r hr hrm => ?_⟩
    obtain ⟨k, hk⟩ := (h m hmM).2 r hr hrm
    rw [← hk] at hrm ⊢
    rw [hq]
    fin_cases k
    · exact absurd hrm h0
    · exact absurd hrm h1
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  have hx : ∀ k : Fin 5, 1 / ((q k : ℚ) - 1) ≤
      1 / ((firstPrimes (Fin.natAdd 2 k) : ℚ) - 1) := fun k => by
    rw [hq]
    exact weight_prime_le (by fin_cases k <;> decide) (hle _)
  refine region_of_sum_lt ((sum_le hqinj hqp hover hx).trans_lt ?_)
  rw [Fin.prod_univ_five]
  have e0 : firstPrimes (Fin.natAdd 2 (0 : Fin 5)) = 5 := rfl
  have e1 : firstPrimes (Fin.natAdd 2 (1 : Fin 5)) = 7 := rfl
  have e2 : firstPrimes (Fin.natAdd 2 (2 : Fin 5)) = 11 := rfl
  have e3 : firstPrimes (Fin.natAdd 2 (3 : Fin 5)) = 13 := rfl
  have e4 : firstPrimes (Fin.natAdd 2 (4 : Fin 5)) = 17 := rfl
  rw [e0, e1, e2, e3, e4]
  norm_num

/-- The moduli that are divisible neither by the smallest prime nor by another one. -/
theorem trunc_two_nonneg_of_omit (hmono : StrictMono p) (hp : ∀ k, (p k).Prime) {G : Finset ℕ}
    (h : Over p G) {i : Fin 6} (h0 : ∀ m ∈ G, ¬ p 0 ∣ m) (hi : ∀ m ∈ G, ¬ p i.succ ∣ m) :
    0 ≤ trunc G 2 := by
  have hle := firstPrimes_le hmono hp
  obtain ⟨q, hq⟩ : ∃ q : Fin 5 → ℕ, q = fun k => p (i.succAbove k).succ := ⟨_, rfl⟩
  have hqinj : Function.Injective q := by
    intro a b hab
    rw [hq] at hab
    exact Fin.succAbove_right_injective (Fin.succ_injective 6 (hmono.injective hab))
  have hqp : ∀ k, (q k).Prime := fun k => by rw [hq]; exact hp _
  have hover : Over q G := by
    intro m hm
    refine ⟨(h m hm).1, fun r hr hrm => ?_⟩
    obtain ⟨k, hk⟩ := (h m hm).2 r hr hrm
    rw [← hk] at hrm ⊢
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact h0 m hm hrm
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hk0
    have hji : j ≠ i := by
      rintro rfl
      exact hi m hm hrm
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
    exact ⟨l, by rw [hq]⟩
  refine trunc_two_nonneg hqinj hqp (fun k => ?_) hover
  have hge : p (k.castSucc).succ ≤ q k := by
    rw [hq]
    refine hmono.monotone (Fin.succ_le_succ_iff.2 ?_)
    rcases Fin.lt_or_ge k.castSucc i with hlt | hge
    · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    · rw [Fin.succAbove_of_le_castSucc _ _ hge]
      exact Fin.castSucc_le_succ k
  have hP := (hle (k.castSucc).succ).trans hge
  refine (weight_prime_le (by fin_cases k <;> decide) hP).trans (le_of_eq ?_)
  fin_cases k
  · change 1 / (((3 : ℕ) : ℚ) - 1) = 1 / 2
    norm_num
  · change 1 / (((5 : ℕ) : ℚ) - 1) = 1 / 4
    norm_num
  · change 1 / (((7 : ℕ) : ℚ) - 1) = 1 / 6
    norm_num
  · change 1 / (((11 : ℕ) : ℚ) - 1) = 1 / 10
    norm_num
  · change 1 / (((13 : ℕ) : ℚ) - 1) = 1 / 12
    norm_num

/-- The weight of the powers of the smallest prime. -/
theorem weight_powers_le (hmono : StrictMono p) (hp : ∀ k, (p k).Prime) (h : Over p M) :
    weight p M {0} ≤ 1 := by
  refine (weight_le_prod hmono.injective hp h {0}).trans ?_
  rw [prod_singleton]
  have h2 : (2 : ℚ) ≤ p 0 := by exact_mod_cast (hp 0).two_le
  rw [div_le_one (by linarith)]
  linarith

/-- If the full sum of the moduli that are not divisible by the smallest prime is not positive,
then neither is the truncated sum. -/
theorem trunc_three_nonpos (hmono : StrictMono p) (hp : ∀ k, (p k).Prime) (h : Over p M)
    (hN : full {m ∈ M | ¬ p 0 ∣ m} ≤ 0) : trunc M 3 ≤ 0 := by
  obtain ⟨N, hNdef⟩ : ∃ N, N = {m ∈ M | ¬ p 0 ∣ m} := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = {m ∈ M | p 0 ∣ m} := ⟨_, rfl⟩
  rw [← hNdef] at hN
  have hNM : N ⊆ M := by rw [hNdef]; exact filter_subset _ _
  have hAM : A ⊆ M := by rw [hA]; exact filter_subset _ _
  have hun : A ∪ N = M := by
    rw [hA, hNdef]
    exact filter_union_filter_not_eq _ M
  have hdis : Disjoint A N := by
    rw [hA, hNdef]
    exact disjoint_filter_filter_not M M _
  have hAdvd : ∀ m ∈ A, p 0 ∣ m := fun m hm => by
    rw [hA] at hm
    exact (mem_filter.1 hm).2
  have hNdvd : ∀ m ∈ N, ¬ p 0 ∣ m := fun m hm => by
    rw [hNdef] at hm
    exact (mem_filter.1 hm).2
  have hAc : ∀ m ∈ A, ∀ n ∈ A, ¬ m.Coprime n := fun m hm n hn =>
    Nat.not_coprime_of_dvd_of_dvd (hp 0).one_lt (hAdvd m hm) (hAdvd n hn)
  have hpiv := pivot (f := fun F => trunc F 3) (g := fun F => trunc F 2)
    (fun F m hm => trunc_insert hm 2) hdis hAc
  rw [hun] at hpiv
  have hN3 : trunc N 3 ≤ 0 := (trunc_three_le_full (sum_le_five hmono hp (h.subset hNM))).trans hN
  -- the powers of the smallest prime
  have hsplit : ∑ m ∈ A, 1 / (m : ℚ) * trunc (coprimeTo N m) 2 ≥
      (∑ m ∈ A with supp p m = {0}, 1 / (m : ℚ)) * trunc N 2 := by
    rw [← sum_filter_add_sum_filter_not A (fun m => supp p m = {0}), sum_mul]
    have h1 : ∑ m ∈ A with supp p m = {0}, 1 / (m : ℚ) * trunc (coprimeTo N m) 2 =
        ∑ m ∈ A with supp p m = {0}, 1 / (m : ℚ) * trunc N 2 := by
      refine sum_congr rfl fun m hm => ?_
      obtain ⟨hmA, hms⟩ := mem_filter.1 hm
      have : coprimeTo N m = N := by
        refine filter_true_of_mem fun n hn => ?_
        rw [coprime_iff_disjoint hp h (hAM hmA), hms, disjoint_singleton_left, mem_supp]
        exact hNdvd n hn
      rw [this]
    have h2 : 0 ≤ ∑ m ∈ A with ¬ supp p m = {0}, 1 / (m : ℚ) * trunc (coprimeTo N m) 2 := by
      refine sum_nonneg fun m hm => mul_nonneg (by positivity) ?_
      obtain ⟨hmA, hms⟩ := mem_filter.1 hm
      obtain ⟨k, hk0, hkm⟩ : ∃ k, k ≠ 0 ∧ p k ∣ m := by
        by_contra hcon
        push Not at hcon
        refine hms (eq_singleton_iff_unique_mem.2 ⟨mem_supp.2 (hAdvd m hmA), fun k hk => ?_⟩)
        by_contra hk0
        exact hcon k hk0 (mem_supp.1 hk)
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hk0
      refine trunc_two_nonneg_of_omit hmono hp
        (h.subset ((coprimeTo_subset N m).trans hNM)) (i := i)
        (fun n hn => hNdvd n (coprimeTo_subset N m hn)) fun n hn hdvd => ?_
      exact Nat.not_coprime_of_dvd_of_dvd (hp i.succ).one_lt hkm hdvd (mem_filter.1 hn).2
    rw [h1]
    linarith
  obtain ⟨c, hc⟩ : ∃ c, c = ∑ m ∈ A with supp p m = {0}, 1 / (m : ℚ) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact sum_nonneg fun _ _ => by positivity
  have hc1 : c ≤ 1 := by
    refine le_trans ?_ (weight_powers_le hmono hp h)
    rw [hc]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hAM) fun _ _ _ => by positivity
  rw [← hc] at hsplit
  have h32 := trunc_three N
  have h3 := coprimeSum_nonneg N 3
  rw [hpiv]
  rcases le_total 0 (trunc N 2) with h2 | h2
  · have := mul_nonneg hc0 h2
    linarith
  · have h4 : c * trunc N 2 ≥ 1 * trunc N 2 := mul_le_mul_of_nonpos_right hc1 h2
    linarith

/-- The uncovered density is at least the truncated sum. -/
theorem trunc_three_le_uncovered (hmono : StrictMono p) (hp : ∀ k, (p k).Prime) (h : Over p M)
    {L : ℕ} (hL : 0 < L) (r : ℕ → ℕ) (hdvd : ∀ m ∈ M, m ∣ L) :
    trunc M 3 ≤ uncovered L r M := by
  rcases le_or_gt (trunc M 3) 0 with hneg | hpos
  · exact hneg.trans (uncovered_nonneg L r M)
  have hU : ∀ (F : Finset ℕ) (m : ℕ), m ∉ F → insert m F ⊆ M →
      uncovered L r F - 1 / m * uncovered L r (coprimeTo F m) ≤ uncovered L r (insert m F) :=
    fun F m _ hsub => uncovered_insert hL r (fun n hn => hdvd n (hsub hn))
      (h m (hsub (mem_insert_self _ _))).1
  obtain ⟨N, hNdef⟩ : ∃ N, N = {m ∈ M | ¬ p 0 ∣ m} := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = {m ∈ M | p 0 ∣ m} := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = {m ∈ N | ¬ p 1 ∣ m} := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = {m ∈ N | p 1 ∣ m} := ⟨_, rfl⟩
  have hNM : N ⊆ M := by rw [hNdef]; exact filter_subset _ _
  have hun : A ∪ N = M := by
    rw [hA, hNdef]
    exact filter_union_filter_not_eq _ M
  have hdis : Disjoint A N := by
    rw [hA, hNdef]
    exact disjoint_filter_filter_not M M _
  have hunN : B ∪ V = N := by
    rw [hB, hV]
    exact filter_union_filter_not_eq _ N
  have hdisN : Disjoint B V := by
    rw [hB, hV]
    exact disjoint_filter_filter_not N N _
  have hAc : ∀ m ∈ A, ∀ n ∈ A, ¬ m.Coprime n := fun m hm n hn => by
    rw [hA] at hm hn
    exact Nat.not_coprime_of_dvd_of_dvd (hp 0).one_lt (mem_filter.1 hm).2 (mem_filter.1 hn).2
  have hBc : ∀ m ∈ B, ∀ n ∈ B, ¬ m.Coprime n := fun m hm n hn => by
    rw [hB] at hm hn
    exact Nat.not_coprime_of_dvd_of_dvd (hp 1).one_lt (mem_filter.1 hm).2 (mem_filter.1 hn).2
  have hNpos : 0 < full N := by
    by_contra hcon
    rw [hNdef, not_lt] at hcon
    exact absurd hpos (not_lt.2 (trunc_three_nonpos hmono hp h hcon))
  have hregV : Region V := by
    rw [hV, hNdef]
    exact region_rest hmono hp h
  have hregN : Region N := by
    rw [← hunN]
    exact region_union hregV hdisN hBc (by rwa [hunN])
  have hfull := pivot (f := full) (g := full) (fun F m hm => full_insert hm) hdis hAc
  rw [hun] at hfull
  have hfullM : trunc M 3 ≤ full M := trunc_three_le_full (sum_le_five hmono hp h)
  have hUM := pivot_le (f := uncovered L r) (g := uncovered L r) (M := M) hU (by rw [hun]) hdis hAc
  rw [hun] at hUM
  have hUN := full_le (U := uncovered L r) (uncovered_empty hL r) hU hNM hregN
  have hratio : full N * ∑ m ∈ A, 1 / (m : ℚ) * uncovered L r (coprimeTo N m) ≤
      uncovered L r N * ∑ m ∈ A, 1 / (m : ℚ) * full (coprimeTo N m) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun m _ => ?_
    have h1 := shearer (U := uncovered L r) hU #N N le_rfl hNM hregN fun x => m.Coprime x
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ 1 / m by positivity)
    unfold coprimeTo
    linarith
  -- the final comparison
  have h1 : uncovered L r N * full M ≤ full N * uncovered L r M := by
    have h2 := mul_le_mul_of_nonneg_left hUM hNpos.le
    rw [hfull]
    linarith
  have h3 : full N * full M ≤ uncovered L r N * full M :=
    mul_le_mul_of_nonneg_right hUN (by linarith)
  exact hfullM.trans (le_of_mul_le_mul_left (h3.trans h1) hNpos)

end Seven

/-- A finite set of at most seven primes is contained in the range of an increasing sequence. -/
theorem exists_primes {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) (hcard : #Q ≤ 7) :
    ∃ p : Fin 7 → ℕ, StrictMono p ∧ (∀ k, (p k).Prime) ∧ ∀ q ∈ Q, ∃ k, p k = q := by
  obtain ⟨R, hR⟩ : ∃ R : Finset ℕ, Q ⊆ R ∧ #R = 7 ∧ ∀ q ∈ R, q.Prime := by
    obtain ⟨d, hd⟩ : ∃ d, #Q + d = 7 := ⟨7 - #Q, by omega⟩
    induction d generalizing Q with
    | zero => exact ⟨Q, Subset.refl _, hd, hQ⟩
    | succ d ih =>
      obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (Q.sup id + 1)
      have hqQ : q ∉ Q := fun h => by
        have : q ≤ Q.sup id := le_sup (f := id) h
        omega
      obtain ⟨R, hR1, hR2, hR3⟩ := ih (Q := insert q Q) (fun x hx => by
        rcases mem_insert.1 hx with rfl | hx
        · exact hq2
        · exact hQ x hx) (by rw [card_insert_of_notMem hqQ]; omega)
        (by rw [card_insert_of_notMem hqQ]; omega)
      exact ⟨R, (subset_insert _ _).trans hR1, hR2, hR3⟩
  obtain ⟨hR1, hR2, hR3⟩ := hR
  refine ⟨R.orderEmbOfFin hR2, (R.orderEmbOfFin hR2).strictMono,
    fun k => hR3 _ (orderEmbOfFin_mem R hR2 k), fun q hq => ?_⟩
  have : q ∈ Set.range (R.orderEmbOfFin hR2) := by
    rw [range_orderEmbOfFin]
    exact hR1 hq
  exact this

/-- The bound holds for at most seven primes. -/
theorem main_seven : StatementSeven := by
  intro M r hM hcard
  obtain ⟨p, hmono, hp, hrange⟩ := exists_primes
    (fun q hq => Nat.prime_of_mem_primeFactors hq) hcard
  have hL := lcm_pos hM
  have hover : Over p M := fun m hm => ⟨hM m hm, fun q hq hqm => hrange q (by
    rw [Nat.mem_primeFactors]
    exact ⟨hq, hqm.trans (dvd_lcm (f := id) hm), hL.ne'⟩)⟩
  have h := trunc_three_le_uncovered hmono hp hover hL r fun m hm => dvd_lcm (f := id) hm
  rw [density_eq hM, bound_eq]
  linarith

/-- A system with at most seven primes and with a bound below one does not cover all integers. -/
theorem density_lt_one {M : Finset ℕ} {r : ℕ → ℕ} (hM : ∀ m ∈ M, 1 < m)
    (hcard : #(M.lcm id).primeFactors ≤ 7) (hb : bound M < 1) : density M r < 1 :=
  (main_seven M r hM hcard).trans_lt hb

end CoprimeDensity
