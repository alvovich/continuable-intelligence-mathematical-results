import SSMComposition.Lower
import SSMComposition.RandomPotential
import SSMComposition.RandomStatement

set_option autoImplicit false

/-!
# The lower bound for randomised SSMs
-/

namespace SSMComposition

open Finset MeasureTheory Potential
open scoped BigOperators

/-- The instance of the composition task carried by a family of tables: the first `g` functions are
the identity. -/
def tablesInstance {N L : ℕ} (g : ℕ) (o : Fin N) (f : Tables N L) :
    (composition N (g + L)).Instance :=
  (f 0 o, fun i => if h : (i : ℕ) < g then id else f ⟨i - g + 1, by omega⟩)

theorem stream_prefix {N L : ℕ} (g : ℕ) (o : Fin N) (f f' : Tables N L) (hf : f 0 = f' 0) {b : ℕ}
    (hb : b ≤ g) (j : ℕ) (hj : j < blockLength N b) :
    (composition N (g + L)).stream (tablesInstance g o f) (blockStart N b + j + 1) =
      (composition N (g + L)).stream (tablesInstance g o f') (blockStart N b + j + 1) := by
  cases b with
  | zero =>
    have : j = 0 := by simp only [blockLength] at hj; omega
    subst this
    change (composition N (g + L)).stream (tablesInstance g o f) 1 =
      (composition N (g + L)).stream (tablesInstance g o f') 1
    rw [composition_stream_one, composition_stream_one]
    simp only [tablesInstance, hf]
  | succ b =>
    simp only [blockLength] at hj
    have ht : blockStart N (b + 1) + j + 1 =
        2 + ((⟨b, by omega⟩ : Fin (g + L)) : ℕ) * N + (⟨j, hj⟩ : Fin N) := by
      simp only [blockStart]; ring
    rw [ht, composition_stream_entry, composition_stream_entry]
    simp only [tablesInstance, show b < g by omega, dite_true]

theorem stream_table {N L : ℕ} (g : ℕ) (o : Fin N) (f f' : Tables N L) (i : Fin (L + 1))
    (h0 : 0 < (i : ℕ)) (hf : f i = f' i) (j : ℕ) (hj : j < blockLength N (g + i)) :
    (composition N (g + L)).stream (tablesInstance g o f) (blockStart N (g + i) + j + 1) =
      (composition N (g + L)).stream (tablesInstance g o f') (blockStart N (g + i) + j + 1) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by simp only at h0; omega⟩
  simp only [blockLength] at hj
  have ht : blockStart N (g + (k + 1)) + j + 1 =
      2 + ((⟨g + k, by omega⟩ : Fin (g + L)) : ℕ) * N + (⟨j, hj⟩ : Fin N) := by
    change 1 + (g + k) * N + j + 1 = 2 + (g + k) * N + j
    ring
  simp only
  rw [ht, composition_stream_entry, composition_stream_entry]
  simp only [tablesInstance, show ¬ g + k < g by omega, dite_false, Nat.add_sub_cancel_left, hf]

theorem pointer_prefix {N L : ℕ} (g : ℕ) (o : Fin N) (f : Tables N L) :
    ∀ i ≤ g, pointer (tablesInstance g o f).1 (tablesInstance g o f).2 i = f 0 o
  | 0, _ => rfl
  | i + 1, hi => by
    rw [pointer, dif_pos (by omega), pointer_prefix g o f i (by omega)]
    simp only [tablesInstance, show i < g by omega, dite_true, id_eq]

theorem pointer_eq_tableWalk {N L : ℕ} (g : ℕ) (o : Fin N) (f : Tables N L) :
    ∀ i ≤ L, pointer (tablesInstance g o f).1 (tablesInstance g o f).2 (g + i) = walk o f (i + 1)
  | 0, _ => by
    rw [add_zero, pointer_prefix g o f g le_rfl]
    rfl
  | i + 1, hi => by
    rw [← add_assoc, pointer, dif_pos (by omega), pointer_eq_tableWalk g o f i (by omega)]
    rw [show walk o f (i + 1 + 1) = f ⟨i + 1, by omega⟩ (walk o f (i + 1)) by
      rw [walk, dif_pos (by omega)]]
    simp only [tablesInstance, show ¬ g + i < g by omega, dite_false, Nat.add_sub_cancel_left]

theorem sum_sub_range (n : ℕ) : ∑ ℓ ∈ range n, ((n : ℝ) - ℓ) = n * (n + 1) / 2 := by
  have h : ∑ ℓ ∈ range n, (ℓ : ℝ) = n * (n - 1) / 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [sum_sub_distrib, h, sum_const, card_range, nsmul_eq_mul]
  ring

open Classical in
/-- The average success of one SSM over the instances with uniform tables. -/
theorem average_success_le {L d m N g : ℕ} (S : SSM L d m) (dec : (Fin m → ℝ) → ℕ) (hL : 1 ≤ L)
    (V : Finset (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ))) {c : ℝ} (hc : Real.log #V ≤ c)
    (hV : ∀ I ℓ s j, 1 ≤ ℓ → ℓ ≤ L → 1 ≤ j → s + j ≤ (composition N (g + L)).length →
      S.segment ((composition N (g + L)).stream I) ℓ s j ∈ V) (o : Fin N) :
    𝔼 f : Tables N L, (if dec (S.y ((composition N (g + L)).stream (tablesInstance g o f)) L
        (composition N (g + L)).length) = (composition N (g + L)).answer (tablesInstance g o f)
      then (1 : ℝ) else 0) ≤ (Real.exp 1 - 1) / N * (L * (L + 1) / 2 * c + 2) := by
  have hN := o.pos
  let e : Fin N := ⟨N - 1, by omega⟩
  let str : Tables N L → ℕ → ℕ := fun f =>
    (composition N (g + L)).stream (tablesInstance g o f)
  let σ : ℕ → Fin (L + 1) → Tables N L → ℕ → Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) :=
    fun ℓ i f => if ℓ < L then
      if (i : ℕ) = 0 then fun b => if b ≤ g then S.blockSummary N (str f) ℓ b else 0
      else fun _ => S.blockSummary N (str f) ℓ (g + i)
    else 0
  -- the summaries of the prefix and of the tables determine all summaries
  have below : ∀ (n i : ℕ) (f f' : Tables N L), n ≤ L → i ≤ L →
      (∀ ℓ < n, ∀ i' : Fin (L + 1), (i' : ℕ) ≤ i → σ ℓ i' f = σ ℓ i' f') →
      ∀ ℓ < n, ∀ b ≤ g + i, S.blockSummary N (str f) ℓ b = S.blockSummary N (str f') ℓ b := by
    intro n i f f' hn hi h ℓ hℓ b hb
    by_cases hbg : b ≤ g
    · have := congrFun (h ℓ hℓ 0 (by simp)) b
      simpa only [σ, show ℓ < L by omega, Fin.val_zero, hbg, if_true] using this
    · have := congrFun (h ℓ hℓ ⟨b - g, by omega⟩ (by simp only; omega)) 0
      simpa only [σ, show ℓ < L by omega, show b - g ≠ 0 by omega, if_true, if_false,
        show g + (b - g) = b by omega] using this
  have pre : ∀ f f' : Tables N L, f 0 = f' 0 → ∀ ℓ, ∀ b ≤ g,
      S.blockSummary N (str f) ℓ b = S.blockSummary N (str f') ℓ b := by
    intro f f' hf ℓ
    induction ℓ using Nat.strong_induction_on with
    | _ ℓ ih =>
      intro b hb
      exact S.blockSummary_congr N ℓ b (fun j hj => stream_prefix g o f f' hf hb j hj)
        fun ℓ' hℓ' b' hb' => ih ℓ' hℓ' b' (by omega)
  have dep : ∀ ℓ i f f', f i = f' i → (∀ ℓ' < ℓ, ∀ i' < i, σ ℓ' i' f = σ ℓ' i' f') →
      σ ℓ i f = σ ℓ i f' := by
    intro ℓ i f f' hf h
    by_cases hℓ : ℓ < L
    swap
    · simp only [σ, hℓ, if_false]
    by_cases hi : (i : ℕ) = 0
    · obtain rfl : i = 0 := Fin.ext hi
      funext b
      by_cases hb : b ≤ g
      · simp only [σ, hℓ, Fin.val_zero, hb, if_true, pre f f' hf ℓ b hb]
      · simp only [σ, hℓ, Fin.val_zero, hb, if_true, if_false]
    · simp only [σ, hℓ, hi, if_true, if_false]
      funext _
      refine S.blockSummary_congr N ℓ (g + i)
        (fun j hj => stream_table g o f f' i (by omega) hf j hj) ?_
      intro ℓ' hℓ' b hb
      exact below ℓ (i - 1) f f' hℓ.le (by omega)
        (fun ℓ'' h1 i' h2 => h ℓ'' h1 i' (Fin.lt_def.mpr (by omega))) ℓ' hℓ' b (by omega)
  let W : ℕ → Finset (ℕ → Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)) := fun ℓ =>
    if ℓ < L then V.image fun v _ => v else {0}
  have hmemV : ∀ ℓ i f, 0 < i → σ ℓ i f ∈ W ℓ := by
    intro ℓ i f h0
    by_cases hℓ : ℓ < L
    swap
    · simp [σ, W, hℓ]
    have h0' : (i : ℕ) ≠ 0 := by
      have := Fin.lt_def.mp h0
      simp only [Fin.val_zero] at this
      omega
    simp only [σ, W, hℓ, h0', if_true, if_false]
    refine mem_image_of_mem (fun v _ => v) (hV _ _ _ _ (by omega) (by omega) ?_ ?_)
    · rw [show g + (i : ℕ) = (g + i - 1) + 1 by omega]
      simp only [blockLength]
      omega
    · rw [← blockStart_succ]
      simp only [blockStart, composition]
      have := Nat.mul_le_mul (show g + (i : ℕ) ≤ g + L by omega) (le_refl N)
      omega
  have hn : (composition N (g + L)).length = blockStart N (g + L + 1) := by
    simp only [composition, blockStart]
  have hpred : ∀ f f', f (Fin.last L) e = f' (Fin.last L) e →
      (∀ ℓ < L, ∀ i, σ ℓ i f = σ ℓ i f') →
        dec (S.y (str f) L (composition N (g + L)).length) =
          dec (S.y (str f') L (composition N (g + L)).length) := by
    intro f f' he h
    rw [hn]
    refine congrArg dec (S.output_congr N L (g + L) ?_ ?_ L le_rfl)
    · have ht : blockStart N (g + L + 1) =
          2 + ((⟨g + L - 1, by omega⟩ : Fin (g + L)) : ℕ) * N + (e : Fin N) := by
        obtain ⟨k, hk⟩ : ∃ k, g + L = k + 1 := ⟨g + L - 1, by omega⟩
        simp only [hk, blockStart, e, add_mul, one_mul, Nat.add_sub_cancel]
        omega
      simp only [str]
      rw [ht, composition_stream_entry, composition_stream_entry]
      have hlast : (⟨g + L - 1 - g + 1, by omega⟩ : Fin (L + 1)) = Fin.last L := by
        rw [Fin.ext_iff, Fin.val_last]
        simp only
        omega
      simp only [tablesInstance, show ¬ g + L - 1 < g by omega, dite_false, hlast, he]
    · exact fun ℓ hℓ b hb => below L L f f' le_rfl le_rfl (fun ℓ hℓ i _ => h ℓ hℓ i) ℓ hℓ b hb
  have hmain := success_le (σ := σ) o e (V := W) (c := fun ℓ => if ℓ < L then c else 0) (by omega)
    dep hmemV (fun ℓ => by
      by_cases hℓ : ℓ < L
      · simp only [W, hℓ, if_true]
        rcases Nat.eq_zero_or_pos #(V.image fun v (_ : ℕ) => v) with h0 | h0
        · rw [h0, Nat.cast_zero, Real.log_zero]
          exact (Real.log_natCast_nonneg _).trans hc
        · exact (Real.log_le_log (by exact_mod_cast h0)
            (by exact_mod_cast card_image_le)).trans hc
      · simp [W, hℓ]) _ hpred
  have hsum : ∑ ℓ ∈ range L, ((L : ℝ) - ℓ) * (if ℓ < L then c else 0) =
      L * (L + 1) / 2 * c := by
    rw [← sum_sub_range, sum_mul]
    exact sum_congr rfl fun ℓ hℓ => by rw [if_pos (mem_range.mp hℓ)]
  rw [hsum] at hmain
  refine le_trans (le_of_eq ?_) hmain
  refine expect_congr rfl fun f _ => ?_
  have : (composition N (g + L)).answer (tablesInstance g o f) = walk o f (L + 1) := by
    simp only [composition]
    rw [pointer_eq_tableWalk g o f L le_rfl]
  rw [this]

open Classical in
/-- Some element of the probability space does as well as the average over uniform instances. -/
theorem exists_average {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] [Nonempty ι] (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i)) {δ : ℝ}
    (hδ : ∀ i, δ ≤ μ.real (E i)) : ∃ ω, δ ≤ 𝔼 i, if ω ∈ E i then (1 : ℝ) else 0 := by
  by_contra hcon
  push Not at hcon
  have hint : ∀ i, Integrable (fun ω => if ω ∈ E i then (1 : ℝ) else 0) μ := fun i =>
    (integrable_const (1 : ℝ)).indicator (hE i)
  have hI : ∀ i, ∫ ω, (if ω ∈ E i then (1 : ℝ) else 0) ∂μ = μ.real (E i) := fun i => by
    have := integral_indicator_one (μ := μ) (hE i)
    rw [← this]
    rfl
  have h1 : ∫ ω, (𝔼 i, if ω ∈ E i then (1 : ℝ) else 0) ∂μ = 𝔼 i, μ.real (E i) := by
    simp only [Fintype.expect_eq_sum_div_card]
    rw [integral_div, integral_finsetSum _ fun i _ => hint i]
    simp only [hI]
  have h2 : δ ≤ 𝔼 i, μ.real (E i) := le_expect univ_nonempty fun i _ => hδ i
  have hint' : Integrable (fun ω => 𝔼 i, if ω ∈ E i then (1 : ℝ) else 0) μ := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact (integrable_finsetSum _ fun i _ => hint i).div_const _
  have h3 : 0 < ∫ ω, (δ - 𝔼 i, if ω ∈ E i then (1 : ℝ) else 0) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun ω => (sub_pos.mpr (hcon ω)).le)
      ((integrable_const δ).sub hint')]
    have : Function.support (fun ω => δ - 𝔼 i, if ω ∈ E i then (1 : ℝ) else 0) = Set.univ :=
      Set.eq_univ_of_forall fun ω => (sub_pos.mpr (hcon ω)).ne'
    rw [this, measure_univ]
    exact one_pos
  rw [integral_sub (integrable_const δ) hint', h1, integral_const] at h3
  simp only [probReal_univ, smul_eq_mul, one_mul] at h3
  linarith

open Classical in
/-- The bound in terms of the number `2 ^ c` of possible summaries. -/
theorem randomized_core {L d m N K c : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : Ω → SSM L d m) (hL : 1 ≤ L) (hLK : L ≤ K)
    (hV : ∀ ω, ∃ V : Finset (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)), V.card ≤ 2 ^ c ∧
      ∀ I ℓ s j, 1 ≤ ℓ → ℓ ≤ L → 1 ≤ j → s + j ≤ (composition N K).length →
        (S ω).segment ((composition N K).stream I) ℓ s j ∈ V) {δ : ℝ}
    (hS : SolvesWithProbability μ S (composition N K) δ) :
    δ * N ≤ (Real.exp 1 - 1) * (L * (L + 1) / 2 * (c * Real.log 2) + 2) := by
  have he : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero, mul_zero]
    positivity
  obtain ⟨g, rfl⟩ : ∃ g, K = g + L := ⟨K - L, by omega⟩
  let o : Fin N := ⟨0, hN⟩
  obtain ⟨dec, hdec⟩ := hS
  have : Nonempty (Tables N L) := ⟨fun _ _ => o⟩
  obtain ⟨ω, hω⟩ := exists_average μ (fun f : Tables N L => {ω | dec ω ((S ω).y
    ((composition N (g + L)).stream (tablesInstance g o f)) L (composition N (g + L)).length) =
      (composition N (g + L)).answer (tablesInstance g o f)})
    (fun f => (hdec _).1) fun f => (hdec _).2
  obtain ⟨V, hV, hmem⟩ := hV ω
  have hlog : Real.log #V ≤ c * Real.log 2 := by
    rcases Nat.eq_zero_or_pos #V with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    · rw [← Real.log_pow]
      exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hV)
  simp only [Set.mem_ofPred_eq] at hω
  have h := average_success_le (S ω) (dec ω) hL V hlog hmem o
  replace h := le_trans (le_of_le_of_eq hω (by congr!)) h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rwa [div_mul_eq_mul_div, le_div_iff₀ hN'] at h

/-- The constants, for an even number `X` of bits. -/
theorem const_bounds {X n : ℕ} {δ : ℝ} (hX2 : Even X)
    (h : δ * n ≤ (Real.exp 1 - 1) * (X / 2 * Real.log 2 + 2)) :
    δ * n ≤ 3 / 5 * X + 7 / 2 ∧ (δ = 2 / 3 → n ≤ X + 5) := by
  obtain ⟨Y, rfl⟩ := hX2
  push_cast at h ⊢
  have he := Real.exp_one_lt_d9
  have he' := Real.add_one_le_exp (1 : ℝ)
  have hl := Real.log_two_lt_d9
  have hl0 := Real.log_two_gt_d9
  have hY : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have hprod : (Real.exp 1 - 1) * Real.log 2 ≤ 1.1911 := by nlinarith
  have h1 : δ * n ≤ 1.1911 * Y + 3.43657 := by nlinarith
  refine ⟨by linarith, fun hδ => ?_⟩
  subst hδ
  have h2 : (n : ℝ) < Y + Y + 6 := by linarith
  have h3 : n < Y + Y + 6 := by exact_mod_cast h2
  omega

theorem main_randomized : RandomizedStatement := by
  intro K L N d m p Ω _ μ _ S hL hLK hp
  have hgen : ∀ δ : ℝ, SolvesWithProbability μ S (composition N K) δ →
      δ * N ≤ (Real.exp 1 - 1) *
        ((L * (L + 1) * ((d ^ 2 + d) * p) : ℕ) / 2 * Real.log 2 + 2) := by
    intro δ hS
    have := randomized_core μ S hL hLK (c := (d ^ 2 + d) * p) (fun ω => by
      obtain ⟨V, hV, h⟩ := hp ω
      obtain ⟨W, hW, hW'⟩ := exists_summaries (d := d) V hV
      exact ⟨W, hW, fun I ℓ s j h1 h2 h3 h4 =>
        hW' _ (h I ℓ s j h1 h2 h3 h4).1 (h I ℓ s j h1 h2 h3 h4).2⟩) hS
    refine this.trans (le_of_eq ?_)
    push_cast
    ring
  have heven : ∀ c, Even (L * (L + 1) * c) := fun c => (Nat.even_mul_succ_self L).mul_right c
  refine ⟨fun hS => ?_, fun hS hd => ?_, fun δ hS => ?_⟩
  · have := (const_bounds (heven _) (hgen _ hS)).2 rfl
    calc N ≤ _ := this
      _ = _ := by ring
  · have := randomized_core μ S hL hLK (c := 2 * d * p) (fun ω => by
      obtain ⟨V, hV, h⟩ := hp ω
      obtain ⟨W, hW, hW'⟩ := exists_diagonal_summaries (d := d) V hV
      exact ⟨W, hW, fun I ℓ s j h1 h2 h3 h4 =>
        hW' _ ((S ω).segment_isDiag (hd ω) _ _ _ _) (h I ℓ s j h1 h2 h3 h4).1
          (h I ℓ s j h1 h2 h3 h4).2⟩) hS
    have := (const_bounds (heven (2 * d * p)) (this.trans (le_of_eq (by
      push_cast
      ring)))).2 rfl
    calc N ≤ _ := this
      _ = _ := by ring
  · have := (const_bounds (heven _) (hgen δ hS)).1
    push_cast at this
    linarith

end SSMComposition
