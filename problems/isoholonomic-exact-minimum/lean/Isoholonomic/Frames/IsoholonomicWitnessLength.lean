import Isoholonomic.Frames.IsoholonomicWitness
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The lengths of the witness loops

The loop of `IsoholonomicWitness` has speed
`√(Σ_j 4π² p_j (1 - p_j) (dψ_(slot j))²)`. At most one slot moves at a time, so its length is

`Σ_s √(Σ_{slot j = s} 4π² p_j (1 - p_j))`.

Two choices of slots are read off for a unitary gate `Γ` with absolute principal arguments `θ`:

* one column per slot, one extra axis: every `N ≥ n + 1` carries a loop with gate `Γ` and
  length `Σ √(θ (2π - θ))` (`exists_loop_sequential`);
* all columns with eigenvalue different from `1` in one slot, on different extra axes: every
  `N ≥ max (n + 1) (2n - k)` carries a loop with gate `Γ` and length `L(Γ)`, the source's
  isoholonomic bound (`exists_tight_loop`). This is the tightness half of the source's claim,
  in the bridge's class of curves. -/

namespace Isoholonomic.Frames.IsoholonomicWitnessLength

open Matrix Set IsoholonomicSpectrum IsoholonomicBridge IsoholonomicArguments
  IsoholonomicInvariance IsoholonomicWitness
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate

noncomputable section

/-! ### The speed of one column -/

theorem speed_algebra (a A b B p c w W : ℂ) (h1 : A * a = 1) (h2 : B * b = 1)
    (h3 : c * c = p * (1 - p)) :
    (W * p * (1 - p) * (A - 1) * B) * (w * p * (1 - p) * (a - 1) * b) +
      (W * c * ((1 - p) * A + p) * B) * (w * c * ((1 - p) * a + p) * b) =
        W * w * (p * (1 - p)) := by
  linear_combination (W * w * B * b * ((1 - p) * A + p) * ((1 - p) * a + p)) * h3 +
    (W * w * B * b * p * (1 - p) * (1 - p)) * h1 + (W * w * p * (1 - p)) * h2

theorem conj_duFn (p s : ℝ) : conj (duFn p s) =
    (2 * Real.pi : ℂ) * (-Complex.I) * p * (1 - p) * (conj (E (2 * Real.pi) s) - 1) *
      conj (E (-(2 * Real.pi * p)) s) := by
  simp only [duFn, map_mul, map_sub, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]

theorem conj_dvFn (p s : ℝ) : conj (dvFn p s) =
    (2 * Real.pi : ℂ) * (-Complex.I) * (Real.sqrt (p * (1 - p)) : ℂ) *
      ((1 - p) * conj (E (2 * Real.pi) s) + p) * conj (E (-(2 * Real.pi * p)) s) := by
  simp only [dvFn, map_mul, map_add, map_sub, map_one, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I]

/-- The squared speed of one column is `4π² p (1 - p)`. -/
theorem speed_identity {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (s : ℝ) :
    conj (duFn p s) * duFn p s + conj (dvFn p s) * dvFn p s =
      4 * (Real.pi : ℂ) ^ 2 * ((p : ℂ) * (1 - p)) := by
  rw [conj_duFn, conj_dvFn, duFn, dvFn]
  refine (speed_algebra _ _ _ _ _ _ _ _ (conj_E_mul _ s) (conj_E_mul _ s)
    (sqrt_mul_self_cast h0 h1)).trans ?_
  linear_combination (-(4 * (Real.pi : ℂ) ^ 2 * p * (1 - p))) * Complex.I_mul_I

/-! ### The time profiles -/

theorem dpsi_nonneg (S s : ℕ) (t : ℝ) : 0 ≤ dpsi S s t :=
  mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (Nat.cast_nonneg _)

theorem dpsi_or {S s s' : ℕ} (h : s ≠ s') (t : ℝ) : dpsi S s t = 0 ∨ dpsi S s' t = 0 :=
  (inactive_or h ((S : ℝ) * t)).imp dpsi_of_inactive dpsi_of_inactive

theorem integral_dpsi {S s : ℕ} (h : s + 1 ≤ S) : ∫ t in (0 : ℝ)..1, dpsi S s t = 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_psi S s t)
    ((continuous_dpsi S s).intervalIntegrable 0 1), psi_one h, psi_zero, sub_zero]

theorem sqrt_sum_single (T : Finset ℕ) (K D : ℕ → ℝ) (hK : ∀ s ∈ T, 0 ≤ K s)
    (hD : ∀ s ∈ T, 0 ≤ D s) (h1 : ∀ s ∈ T, ∀ s' ∈ T, s ≠ s' → D s = 0 ∨ D s' = 0) :
    Real.sqrt (∑ s ∈ T, K s * D s ^ 2) = ∑ s ∈ T, Real.sqrt (K s) * D s := by
  by_cases h : ∃ s ∈ T, D s ≠ 0
  · obtain ⟨s₀, hs₀, hne⟩ := h
    have hz : ∀ s ∈ T, s ≠ s₀ → D s = 0 := fun s hs hss =>
      (h1 s hs s₀ hs₀ hss).resolve_right hne
    rw [Finset.sum_eq_single_of_mem s₀ hs₀ (fun s hs hss => by rw [hz s hs hss]; ring),
      Finset.sum_eq_single_of_mem s₀ hs₀ (fun s hs hss => by rw [hz s hs hss, mul_zero]),
      Real.sqrt_mul (hK s₀ hs₀), Real.sqrt_sq (hD s₀ hs₀)]
  · have hz : ∀ s ∈ T, D s = 0 := fun s hs => by_contra fun hne => h ⟨s, hs, hne⟩
    rw [Finset.sum_eq_zero (fun s hs => by rw [hz s hs]; ring),
      Finset.sum_eq_zero (fun s hs => by rw [hz s hs, mul_zero]), Real.sqrt_zero]

/-! ### The speed and the length of the frame -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {α : Type*} [Fintype α] [DecidableEq α]
variable {S : ℕ} {slot : κ → ℕ} {ax : κ → α} {p : κ → ℝ}

/-- The weight of a slot: the sum of `4π² p (1 - p)` over the columns that move in it. -/
def slotWeight (slot : κ → ℕ) (p : κ → ℝ) (s : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => slot j = s), 4 * Real.pi ^ 2 * (p j * (1 - p j))

omit [DecidableEq κ] in
theorem slotWeight_nonneg (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (s : ℕ) : 0 ≤ slotWeight slot p s :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (mul_nonneg (hp j).1 (sub_nonneg.2 (hp j).2))

theorem trace_wF' (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (t : ℝ) :
    ((wF' S slot ax p t)ᴴ * wF' S slot ax p t).trace.re =
      ∑ j, 4 * Real.pi ^ 2 * (p j * (1 - p j)) * dpsi S (slot j) t ^ 2 := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, wF', frameOf_conjTranspose_mul, if_pos rfl, if_pos rfl]
  have h : conj (dpsi S (slot j) t • duFn (p j) (psi S (slot j) t)) *
        (dpsi S (slot j) t • duFn (p j) (psi S (slot j) t)) +
      conj (dpsi S (slot j) t • dvFn (p j) (psi S (slot j) t)) *
        (dpsi S (slot j) t • dvFn (p j) (psi S (slot j) t)) =
      ((4 * Real.pi ^ 2 * (p j * (1 - p j)) * dpsi S (slot j) t ^ 2 : ℝ) : ℂ) := by
    rw [Complex.real_smul, Complex.real_smul, map_mul, map_mul, Complex.conj_ofReal]
    push_cast
    linear_combination ((dpsi S (slot j) t : ℂ)) ^ 2 *
      speed_identity (hp j).1 (hp j).2 (psi S (slot j) t)
  rw [h, Complex.ofReal_re]

omit [DecidableEq κ] in
theorem sum_by_slot (hS : ∀ j, slot j + 1 ≤ S) (t : ℝ) :
    ∑ j, 4 * Real.pi ^ 2 * (p j * (1 - p j)) * dpsi S (slot j) t ^ 2 =
      ∑ s ∈ Finset.range S, slotWeight slot p s * dpsi S s t ^ 2 := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range S) (g := slot)
    (fun j _ => Finset.mem_range.2 (hS j))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [slotWeight, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.1 hj).2]

/-- **The length of a witness loop**: the sum over the slots of the square roots of their
weights. -/
theorem length_of_diagonal {ι : Type*} [Fintype ι] (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hS : ∀ j, slot j + 1 ≤ S) {E₀ : Matrix ι (κ ⊕ α) ℂ} (hE : E₀ᴴ * E₀ = 1)
    {V : Matrix κ κ ℂ} (hV : V ∈ unitary (Matrix κ κ ℂ)) {Q Q' : ℝ → Matrix ι ι ℂ}
    (hL : HorizontalLoop Q Q' (fun t => E₀ * wF S slot ax p t * V)
      (fun t => E₀ * wF' S slot ax p t * V)) :
    length Q' = ∑ s ∈ Finset.range S, Real.sqrt (slotWeight slot p s) := by
  have hVV : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hV
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1, Real.sqrt ((1 / 2 : ℝ) * (Q' t * Q' t).trace.re) =
      ∑ s ∈ Finset.range S, Real.sqrt (slotWeight slot p s) * dpsi S s t := by
    intro t ht
    have e : ((E₀ * wF' S slot ax p t * V)ᴴ * (E₀ * wF' S slot ax p t * V)).trace =
        ((wF' S slot ax p t)ᴴ * wF' S slot ax p t).trace := by
      rw [sandwich hE, Matrix.trace_mul_cycle, hVV, Matrix.one_mul]
    have h := hL.speed_eq ht
    rw [e, trace_wF' hp, sum_by_slot hS] at h
    rw [h]
    exact sqrt_sum_single _ _ _ (fun s _ => slotWeight_nonneg hp s)
      (fun s _ => dpsi_nonneg S s t) (fun s _ s' _ hss => dpsi_or hss t)
  rw [length, intervalIntegral.integral_congr
      (g := fun t => ∑ s ∈ Finset.range S, Real.sqrt (slotWeight slot p s) * dpsi S s t)
      (fun t ht => hspeed t (by rwa [uIcc_of_le zero_le_one] at ht)),
    intervalIntegral.integral_finsetSum
      (f := fun s t => Real.sqrt (slotWeight slot p s) * dpsi S s t) (fun s _ =>
      (continuous_const.mul (continuous_dpsi S s)).intervalIntegrable 0 1)]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [intervalIntegral.integral_const_mul, integral_dpsi (Finset.mem_range.1 hs), mul_one]

/-! ### Sums over the spectrum of a gate -/

omit [DecidableEq κ] in
theorem sum_absArgs_of_roots [DecidableEq κ] {Γ : Matrix κ κ ℂ} {q : κ → ℝ}
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1)
    (hroots : Γ.charpoly.roots = Finset.univ.val.map fun j =>
      Complex.exp (-(2 * Real.pi * Complex.I) * (q j : ℂ))) (g : ℝ → ℝ) :
    ((absArgs Γ).map fun a => g (a * (2 * Real.pi - a))).sum =
      ∑ j, g (4 * Real.pi ^ 2 * (q j * (1 - q j))) := by
  rw [absArgs, hroots, Multiset.map_map, Multiset.map_map, Finset.sum_eq_multiset_sum]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun j _ => ?_)
  simp only [Function.comp_apply]
  rw [angle_term (hq j).1 (hq j).2]
  congr 1
  ring

/-- The columns whose eigenvalue differs from `1` are at most `n - k`. -/
theorem card_nonunit_le {Γ : Matrix κ κ ℂ} {q : κ → ℝ} (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1)
    (hroots : Γ.charpoly.roots = Finset.univ.val.map fun j =>
      Complex.exp (-(2 * Real.pi * Complex.I) * (q j : ℂ))) :
    Fintype.card {j // q j * (1 - q j) ≠ 0} + unitCount Γ ≤ Fintype.card κ := by
  have hc1 : unitCount Γ = (Finset.univ.filter fun j =>
      1 = Complex.exp (-(2 * Real.pi * Complex.I) * (q j : ℂ))).card := by
    rw [unitCount, hroots, Multiset.count_map]
    rfl
  have hsub : (Finset.univ.filter fun j => q j * (1 - q j) ≠ 0) ⊆ Finset.univ.filter fun j =>
      ¬ 1 = Complex.exp (-(2 * Real.pi * Complex.I) * (q j : ℂ)) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, fun h1 => hj.2 ?_⟩
    have ha := angle_term (hq j).1 (hq j).2
    rw [← h1, Complex.arg_one, abs_zero, zero_mul] at ha
    have h0 : q j - q j ^ 2 = 0 := (mul_eq_zero.1 ha.symm).resolve_left (by positivity)
    linear_combination h0
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset κ))
    (p := fun j => 1 = Complex.exp (-(2 * Real.pi * Complex.I) * (q j : ℂ)))
  rw [Finset.card_univ] at hsum
  have hle := Finset.card_le_card hsub
  rw [Fintype.card_subtype, hc1]
  omega

/-! ### One column per slot -/

omit [DecidableEq κ] in
theorem sum_slots_pos (q : κ → ℝ) :
    ∑ s ∈ Finset.range (Fintype.card κ), Real.sqrt (slotWeight pos q s) =
      ∑ j, Real.sqrt (4 * Real.pi ^ 2 * (q j * (1 - q j))) := by
  rw [← Fin.sum_univ_eq_sum_range (fun s => Real.sqrt (slotWeight pos q s)),
    ← Equiv.sum_comp (Fintype.equivFin κ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hf : (Finset.univ.filter fun j' : κ => pos j' = (Fintype.equivFin κ j : ℕ)) = {j} := by
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => by_contra fun hne => pos_ne hne h, fun h => by rw [h]; rfl⟩
  rw [slotWeight, hf, Finset.sum_singleton]

/-- For every unitary gate and every `N ≥ n + 1` there is a loop with that gate whose length
is `Σ √(θ (2π - θ))` over the absolute principal arguments `θ` of the gate's eigenvalues. -/
theorem exists_loop_sequential {ι : Type*} [Fintype ι] (Γ : Matrix κ κ ℂ)
    (hΓ : Γ ∈ unitary (Matrix κ κ ℂ)) (hN : Fintype.card κ + 1 ≤ Fintype.card ι) :
    ∃ (Q Q' : ℝ → Matrix ι ι ℂ) (F F' : ℝ → Matrix ι κ ℂ), HorizontalLoop Q Q' F F' ∧
      holonomy F = Γ ∧
      length Q' = ((absArgs Γ).map fun a => Real.sqrt (a * (2 * Real.pi - a))).sum := by
  obtain ⟨q, V, hq, hV, hΓq, hroots⟩ := gate_eq_conj_diagonal hΓ
  obtain ⟨E₀, hE⟩ := exists_isometry (β := κ ⊕ Unit) (ι := ι)
    (by rw [Fintype.card_sum, Fintype.card_unit]; exact hN)
  obtain ⟨Q, Q', hL⟩ := loop_of_diagonal (S := Fintype.card κ) (slot := pos)
    (fun _ => ()) q hq (fun j j' h _ => pos_ne h) pos_lt hE hV
  refine ⟨Q, Q', _, _, hL, (holonomy_of_diagonal _ q pos_lt hE V).trans hΓq.symm, ?_⟩
  rw [length_of_diagonal hq pos_lt hE hV hL, sum_slots_pos, sum_absArgs_of_roots hq hroots]

/-! ### All moving columns in one slot -/

/-- Slots for the tight loop: every column whose eigenvalue differs from `1` moves in slot `0`;
the others (which do not move) get slots of their own. -/
def tightSlot (q : κ → ℝ) (j : κ) : ℕ := if q j * (1 - q j) = 0 then 1 + pos j else 0

omit [DecidableEq κ] in
theorem tightSlot_lt (q : κ → ℝ) (j : κ) : tightSlot q j + 1 ≤ Fintype.card κ + 1 := by
  have h := pos_lt j
  rw [tightSlot]
  split_ifs <;> omega

omit [DecidableEq κ] in
theorem sum_slots_tight (q : κ → ℝ) :
    ∑ s ∈ Finset.range (Fintype.card κ + 1), Real.sqrt (slotWeight (tightSlot q) q s) =
      Real.sqrt (∑ j, 4 * Real.pi ^ 2 * (q j * (1 - q j))) := by
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (Nat.succ_pos _))]
  · congr 1
    rw [slotWeight]
    refine Finset.sum_filter_of_ne fun j _ hne => ?_
    have h : q j * (1 - q j) ≠ 0 := fun h => hne (by rw [h, mul_zero])
    rw [tightSlot, if_neg h]
  · intro s _ hs
    rw [slotWeight, Finset.sum_eq_zero, Real.sqrt_zero]
    intro j hj
    have hsl := (Finset.mem_filter.1 hj).2
    have h : q j * (1 - q j) = 0 := by
      by_contra h
      rw [tightSlot, if_neg h] at hsl
      exact hs hsl.symm
    rw [h, mul_zero]

/-- **Tightness in the bridge's class.** For every unitary gate `Γ` on `ℂ^n` with `k`
eigenvalues equal to `1` and every `N ≥ n + 1` with `N ≥ 2n - k` there is a loop with gate
`Γ` whose squared length is the source's squared isoholonomic bound. -/
theorem exists_tight_loop {ι : Type*} [Fintype ι] (Γ : Matrix κ κ ℂ)
    (hΓ : Γ ∈ unitary (Matrix κ κ ℂ)) (h1 : Fintype.card κ + 1 ≤ Fintype.card ι)
    (h2 : 2 * Fintype.card κ ≤ Fintype.card ι + unitCount Γ) :
    ∃ (Q Q' : ℝ → Matrix ι ι ℂ) (F F' : ℝ → Matrix ι κ ℂ), HorizontalLoop Q Q' F F' ∧
      holonomy F = Γ ∧ length Q' ^ 2 = isoBoundSq Γ := by
  obtain ⟨q, V, hq, hV, hΓq, hroots⟩ := gate_eq_conj_diagonal hΓ
  have hcard := card_nonunit_le hq hroots
  obtain ⟨g⟩ : Nonempty ({j // q j * (1 - q j) ≠ 0} ↪
      Fin (Fintype.card ι - Fintype.card κ)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  obtain ⟨ax, hax⟩ : ∃ ax : κ → Fin (Fintype.card ι - Fintype.card κ), ∀ j j', j ≠ j' →
      q j * (1 - q j) ≠ 0 → q j' * (1 - q j') ≠ 0 → ax j ≠ ax j' := by
    refine ⟨fun j => if h : q j * (1 - q j) ≠ 0 then g ⟨j, h⟩ else ⟨0, by omega⟩, ?_⟩
    intro j j' hne hj hj' e
    simp only [dif_pos hj, dif_pos hj'] at e
    exact hne (congrArg Subtype.val (g.injective e))
  have hc : ∀ j j', j ≠ j' → ax j = ax j' → tightSlot q j ≠ tightSlot q j' := by
    intro j j' hne he
    have hpos := pos_ne hne
    by_cases hj : q j * (1 - q j) = 0 <;> by_cases hj' : q j' * (1 - q j') = 0
    · rw [tightSlot, tightSlot, if_pos hj, if_pos hj']
      omega
    · rw [tightSlot, tightSlot, if_pos hj, if_neg hj']
      omega
    · rw [tightSlot, tightSlot, if_neg hj, if_pos hj']
      omega
    · exact absurd he (hax j j' hne hj hj')
  obtain ⟨E₀, hE⟩ := exists_isometry (β := κ ⊕ Fin (Fintype.card ι - Fintype.card κ)) (ι := ι)
    (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
  obtain ⟨Q, Q', hL⟩ := loop_of_diagonal (S := Fintype.card κ + 1) (slot := tightSlot q)
    ax q hq hc (tightSlot_lt q) hE hV
  refine ⟨Q, Q', _, _, hL, (holonomy_of_diagonal _ q (tightSlot_lt q) hE V).trans hΓq.symm, ?_⟩
  rw [length_of_diagonal hq (tightSlot_lt q) hE hV hL, sum_slots_tight, Real.sq_sqrt
    (Finset.sum_nonneg fun j _ =>
      mul_nonneg (by positivity) (mul_nonneg (hq j).1 (sub_nonneg.2 (hq j).2))),
    isoBoundSq_eq_absArgs]
  exact (sum_absArgs_of_roots hq hroots fun x => x).symm

/-! ### Batches -/

/-- **Batched loops.** Let `Γ` be a unitary gate on `ℂ^n` and `N ≥ n`. There are numbers
`q_j ∈ [0, 1]` with the eigenvalues of `Γ` equal to `exp (-2πi q_j)` such that every assignment
of the `n` columns to time slots with at most `N - n` columns per slot is realized by a loop
with gate `Γ` and length `Σ_slots √(Σ_{j in the slot} 4π² q_j (1 - q_j))`. By `angle_term`,
`4π² q_j (1 - q_j) = θ_j (2π - θ_j)` with `θ_j` the absolute principal argument. -/
theorem exists_batched_loop {ι : Type*} [Fintype ι] (Γ : Matrix κ κ ℂ)
    (hΓ : Γ ∈ unitary (Matrix κ κ ℂ)) (hN : Fintype.card κ ≤ Fintype.card ι) :
    ∃ q : κ → ℝ, (∀ j, 0 ≤ q j ∧ q j ≤ 1) ∧
      (Γ.charpoly.roots = Finset.univ.val.map fun j =>
        Complex.exp (-(2 * Real.pi * Complex.I) * (q j : ℂ))) ∧
      ∀ (S : ℕ) (slot : κ → ℕ), (∀ j, slot j + 1 ≤ S) →
        (∀ s, Fintype.card {j // slot j = s} ≤ Fintype.card ι - Fintype.card κ) →
        ∃ (Q Q' : ℝ → Matrix ι ι ℂ) (F F' : ℝ → Matrix ι κ ℂ), HorizontalLoop Q Q' F F' ∧
          holonomy F = Γ ∧
          length Q' = ∑ s ∈ Finset.range S, Real.sqrt (slotWeight slot q s) := by
  obtain ⟨q, V, hq, hV, hΓq, hroots⟩ := gate_eq_conj_diagonal hΓ
  refine ⟨q, hq, hroots, fun S slot hS hfib => ?_⟩
  have hg : ∀ s, Nonempty ({j // slot j = s} ↪ Fin (Fintype.card ι - Fintype.card κ)) :=
    fun s => Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hfib s)
  have g := fun s => (hg s).some
  obtain ⟨ax, hax⟩ : ∃ ax : κ → Fin (Fintype.card ι - Fintype.card κ),
      ∀ (j : κ) (s : ℕ) (h : slot j = s), ax j = g s ⟨j, h⟩ :=
    ⟨fun j => g (slot j) ⟨j, rfl⟩, fun j s h => by subst h; rfl⟩
  have hc : ∀ j j', j ≠ j' → ax j = ax j' → slot j ≠ slot j' := by
    intro j j' hne he hs
    rw [hax j _ hs, hax j' _ rfl] at he
    exact hne (congrArg Subtype.val ((g (slot j')).injective he))
  obtain ⟨E₀, hE⟩ := exists_isometry (β := κ ⊕ Fin (Fintype.card ι - Fintype.card κ)) (ι := ι)
    (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
  obtain ⟨Q, Q', hL⟩ := loop_of_diagonal (S := S) (slot := slot) ax q hq hc hS hE hV
  exact ⟨Q, Q', _, _, hL, (holonomy_of_diagonal _ q hS hE V).trans hΓq.symm,
    length_of_diagonal hq hS hE hV hL⟩

end

end Isoholonomic.Frames.IsoholonomicWitnessLength
