import BigMatchHorizons.Profile
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

open scoped BigOperators Topology
open Finset Filter

namespace BigMatchHorizons

noncomputable def lossSum (p : ℕ → ℝ) (n m : ℕ) : ℝ :=
  ∑ i ∈ range n, |coefficient p m i|

theorem lossSum_eq {p : ℕ → ℝ} {n : ℕ} (hn : 0 < n) :
    lossSum p n n = (n : ℝ) * loss p n := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold lossSum loss
  field_simp

theorem lossSum_prefix (p : ℕ → ℝ) {n m : ℕ} (h : n ≤ m) :
    lossSum p n m ≤ lossSum p m m := by
  apply sum_le_sum_of_subset_of_nonneg (range_mono h)
  intro i _ _
  exact abs_nonneg (coefficient p m i)

theorem coefficient_difference (p : ℕ → ℝ) (n m i : ℕ) :
    coefficient p n i - coefficient p m i = ((m : ℝ) - n) * p i := by
  unfold coefficient
  ring

theorem triangle_cutoff {p : ℕ → ℝ} {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (hp : feasible p m) {e : ℝ} (hen : loss p n ≤ e) (hem : loss p m ≤ e) :
    ((m : ℝ) - n) / (3 * m + n) ≤ e := by
  have hm := hn.trans_le hnm
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hd : 0 ≤ (m : ℝ) - n := sub_nonneg.mpr (by exact_mod_cast hnm)
  have hsum : ((m : ℝ) - n) * mass p n ≤ lossSum p n n + lossSum p n m := by
    unfold mass lossSum
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [← coefficient_difference]
    exact (le_abs_self _).trans (abs_sub _ _)
  have hN := (lossSum_eq (p := p) hn).trans_le
    (mul_le_mul_of_nonneg_left hen hnR.le)
  have hM := (lossSum_prefix p hnm).trans
    ((lossSum_eq (p := p) hm).trans_le (mul_le_mul_of_nonneg_left hem hmR.le))
  have hmass : (1 - e) / 2 ≤ mass p n := by
    have hmin := (minimum_expectedTotal p n).2
    have hall : expectedTotal p n (fun _ => -1) ≤
        (n : ℝ) * (2 * mass p n - 1) := by
      have hsurv := survival_nonneg le_rfl (feasible_prefix hnm hp)
      unfold expectedTotal stoppedPayoff survival
      have hneg (i : ℕ) : mass (fun _ => (-1 : ℝ)) i = -(i : ℝ) := by
        unfold mass
        simp
      simp only [hneg]
      have hbound : (∑ i ∈ range n, p i * (- (i : ℝ) - ((n : ℝ) - i) * -1)) ≤
          (n : ℝ) * mass p n := by
        unfold mass
        rw [mul_sum]
        apply sum_le_sum
        intro i hi
        rw [mul_comm (n : ℝ)]
        apply mul_le_mul_of_nonneg_left _ (hp.1 i ((mem_range.mp hi).trans_le hnm))
        linarith [Nat.cast_nonneg (α := ℝ) i]
      unfold survival at hsurv
      nlinarith
    have hmin' := hmin ⟨fun _ => -1, fun _ => Or.inl rfl, rfl⟩
    change -lossSum p n n ≤ _ at hmin'
    have hfin : -(n : ℝ) * e ≤ (n : ℝ) * (2 * mass p n - 1) := by
      linarith
    have hr : -e ≤ 2 * mass p n - 1 := by
      apply le_of_mul_le_mul_left _ hnR
      linarith
    linarith
  have hmain := (mul_le_mul_of_nonneg_left hmass hd).trans hsum
  apply (div_le_iff₀ (by positivity : 0 < 3 * (m : ℝ) + n)).mpr
  nlinarith

/-- Use equal unconditional stopping masses after n to cancel every later coefficient at m. -/
noncomputable def extendMass (p : ℕ → ℝ) (n m i : ℕ) : ℝ :=
  if i < n then p i else survival p n / ((m : ℝ) - n + 1)

theorem extendMass_before (p : ℕ → ℝ) (n m : ℕ) {i : ℕ} (hi : i ≤ n) :
    mass (extendMass p n m) i = mass p i := by
  unfold mass
  apply sum_congr rfl
  intro j hj
  exact if_pos ((mem_range.mp hj).trans_le hi)

theorem extendMass_after (p : ℕ → ℝ) (n m : ℕ) {i : ℕ} (hi : n ≤ i) :
    mass (extendMass p n m) i = mass p n +
      ((i : ℝ) - n) * (survival p n / ((m : ℝ) - n + 1)) := by
  unfold mass
  rw [← sum_range_add_sum_Ico _ hi]
  change mass (extendMass p n m) n + _ = _
  rw [extendMass_before p n m le_rfl]
  have he :
      (∑ j ∈ Ico n i, extendMass p n m j) =
        ((i : ℝ) - n) * (survival p n / ((m : ℝ) - n + 1)) := by
    calc
      _ = ∑ _j ∈ Ico n i, survival p n / ((m : ℝ) - n + 1) := by
        apply sum_congr rfl
        intro j hj
        exact if_neg (not_lt_of_ge (mem_Ico.mp hj).1)
      _ = _ := by simp [Nat.card_Ico, Nat.cast_sub hi]
  change _ + _ = mass p n + _
  rw [he]

theorem extendMass_feasible {p : ℕ → ℝ} {n m : ℕ} (hnm : n ≤ m)
    (hp : feasible p n) : feasible (extendMass p n m) m := by
  have hd : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hs := survival_nonneg le_rfl hp
  constructor
  · intro i _
    unfold extendMass
    split_ifs with hi
    · exact hp.1 i hi
    · exact div_nonneg hs (by linarith)
  · rw [extendMass_after p n m hnm]
    have h : ((m : ℝ) - n) * (survival p n / ((m : ℝ) - n + 1)) ≤ survival p n := by
      have hpos : 0 < (m : ℝ) - n + 1 := by linarith
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hpos).mpr
      nlinarith
    unfold survival at h ⊢
    linarith

theorem extendMass_coefficient_before (p : ℕ → ℝ) (n m t : ℕ) {i : ℕ} (hi : i < n) :
    coefficient (extendMass p n m) t i = coefficient p t i := by
  unfold coefficient survival
  rw [extendMass_before p n m hi.le]
  simp [extendMass, hi]

theorem extendMass_loss_before (p : ℕ → ℝ) (n m : ℕ) :
    loss (extendMass p n m) n = loss p n := by
  unfold loss
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [extendMass_coefficient_before p n m n (mem_range.mp hi)]

theorem extendMass_coefficient_after (p : ℕ → ℝ) {n m i : ℕ} (hnm : n ≤ m)
    (hi : n ≤ i) : coefficient (extendMass p n m) m i = 0 := by
  have hd : (n : ℝ) ≤ m := by exact_mod_cast hnm
  unfold coefficient survival
  rw [extendMass_after p n m hi]
  unfold extendMass survival
  rw [if_neg (not_lt_of_ge hi)]
  field_simp [show (m : ℝ) - n + 1 ≠ 0 by linarith]
  ring

theorem extendMass_long_loss (p : ℕ → ℝ) {n m : ℕ} (hnm : n ≤ m) :
    loss (extendMass p n m) m = lossSum p n m / m := by
  unfold loss lossSum
  congr 1
  rw [← sum_range_add_sum_Ico _ hnm]
  have hzero : (∑ i ∈ Ico n m, |coefficient (extendMass p n m) m i|) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [extendMass_coefficient_after p hnm (mem_Ico.mp hi).1, abs_zero]
  rw [hzero, add_zero]
  apply sum_congr rfl
  intro i hi
  rw [extendMass_coefficient_before p n m m (mem_range.mp hi)]

theorem long_prefix_error {p : ℕ → ℝ} {n m : ℕ}
    (hp : feasible p n) :
    |lossSum p n m - (m : ℝ) * mass p n| ≤ 2 * n := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have he (i : ℕ) (hi : i < n) :
      |(|coefficient p m i| - (m : ℝ) * p i)| ≤ 1 + (n : ℝ) * p i := by
    have hpi := hp.1 i hi
    have hs := survival_nonneg (Nat.succ_le_of_lt hi) hp
    have hs₁ : survival p (i + 1) ≤ 1 := by
      unfold survival
      linarith [mass_nonneg (feasible_prefix (Nat.succ_le_of_lt hi) hp)]
    have hmul : (i : ℝ) * p i ≤ (n : ℝ) * p i := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) hpi
    have hre : coefficient p m i + (m : ℝ) * p i = survival p (i + 1) + i * p i := by
      rw [survival_succ]
      unfold coefficient
      ring
    have ha : |-(m : ℝ) * p i| = (m : ℝ) * p i := by
      rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hm hpi)]
    rw [← ha]
    calc
      _ ≤ |coefficient p m i - (-(m : ℝ) * p i)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = survival p (i + 1) + i * p i := by
        rw [neg_mul, sub_neg_eq_add, hre, abs_of_nonneg]
        exact add_nonneg hs (mul_nonneg (Nat.cast_nonneg _) hpi)
      _ ≤ 1 + (n : ℝ) * p i := by
        linarith
  unfold lossSum mass
  rw [mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range n, |(|coefficient p m i| - (m : ℝ) * p i)| := by
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range n, (1 + (n : ℝ) * p i) := by
      exact sum_le_sum fun i hi => he i (mem_range.mp hi)
    _ ≤ 2 * n := by
      rw [sum_add_distrib, ← mul_sum]
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
      have h := mul_le_mul_of_nonneg_left hp.2 (Nat.cast_nonneg (α := ℝ) n)
      unfold mass at h
      linarith

noncomputable def sharedLoss (n m : ℕ) : ℝ :=
  sInf {v | ∃ p : ℕ → ℝ, feasible p m ∧ v = max (loss p n) (loss p m)}

noncomputable def prefixLimit (n : ℕ) : ℝ :=
  sInf {v | ∃ p : ℕ → ℝ, feasible p n ∧ v = max (loss p n) (mass p n)}

theorem feasible_zero (n : ℕ) : feasible (fun _ => 0) n := by
  simp [feasible, mass]

theorem sharedSet_nonempty (n m : ℕ) :
    {v | ∃ p : ℕ → ℝ, feasible p m ∧ v = max (loss p n) (loss p m)}.Nonempty :=
  ⟨_, ⟨_, feasible_zero m, rfl⟩⟩

theorem prefixSet_nonempty (n : ℕ) :
    {v | ∃ p : ℕ → ℝ, feasible p n ∧ v = max (loss p n) (mass p n)}.Nonempty :=
  ⟨_, ⟨_, feasible_zero n, rfl⟩⟩

theorem sharedLoss_le {p : ℕ → ℝ} {n m : ℕ} (hp : feasible p m) :
    sharedLoss n m ≤ max (loss p n) (loss p m) :=
  csInf_le ⟨0, fun _ ⟨q, _, he⟩ => he ▸ (loss_nonneg q n).trans (le_max_left _ _)⟩
    ⟨p, hp, rfl⟩

theorem prefixLimit_le {p : ℕ → ℝ} {n : ℕ} (hp : feasible p n) :
    prefixLimit n ≤ max (loss p n) (mass p n) :=
  csInf_le ⟨0, fun _ ⟨q, _, he⟩ => he ▸ (loss_nonneg q n).trans (le_max_left _ _)⟩
    ⟨p, hp, rfl⟩

theorem prefix_error_divided {p : ℕ → ℝ} {n m : ℕ}
    (hp : feasible p n) (hm : 0 < m) :
    |lossSum p n m / m - mass p n| ≤ 2 * n / m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have he : lossSum p n m / m - mass p n =
      (lossSum p n m - (m : ℝ) * mass p n) / m := by
    field_simp
  rw [he, abs_div, abs_of_pos hm']
  exact div_le_div_of_nonneg_right (long_prefix_error hp) hm'.le

theorem sharedLoss_limit_bound {n m : ℕ} (hnm : n ≤ m) (hm : 0 < m) :
    |sharedLoss n m - prefixLimit n| ≤ 2 * n / m := by
  have hpos : 0 ≤ 2 * (n : ℝ) / m := by positivity
  have hl : prefixLimit n - 2 * n / m ≤ sharedLoss n m := by
    apply le_csInf (sharedSet_nonempty n m)
    rintro _ ⟨p, hp, rfl⟩
    have hpn := feasible_prefix hnm hp
    have hbound := (abs_le.mp (prefix_error_divided hpn hm)).1
    have hlong : lossSum p n m / m ≤ loss p m := by
      unfold loss
      exact div_le_div_of_nonneg_right (lossSum_prefix p hnm) (Nat.cast_nonneg _)
    have he : max (loss p n) (mass p n) ≤ max (loss p n) (loss p m) + 2 * n / m := by
      apply max_le
      · linarith [le_max_left (loss p n) (loss p m)]
      · linarith [le_max_right (loss p n) (loss p m)]
    linarith [(prefixLimit_le hpn).trans he]
  have hu : sharedLoss n m - 2 * n / m ≤ prefixLimit n := by
    apply le_csInf (prefixSet_nonempty n)
    rintro _ ⟨p, hp, rfl⟩
    have hq := extendMass_feasible hnm hp
    have hb := sharedLoss_le (n := n) hq
    rw [extendMass_loss_before, extendMass_long_loss p hnm] at hb
    have hbound := (abs_le.mp (prefix_error_divided hp hm)).2
    have he : max (loss p n) (lossSum p n m / m) ≤
        max (loss p n) (mass p n) + 2 * n / m := by
      apply max_le
      · linarith [le_max_left (loss p n) (mass p n)]
      · linarith [le_max_right (loss p n) (mass p n)]
    linarith [hb.trans he]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sharedLoss_tendsto_prefix (n : ℕ) :
    Tendsto (sharedLoss n) atTop (𝓝 (prefixLimit n)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
    (tendsto_const_div_atTop_nhds_zero_nat (2 * (n : ℝ)))
  filter_upwards [eventually_ge_atTop (max n 1)] with m hm
  rw [Real.dist_eq]
  exact sharedLoss_limit_bound ((le_max_left _ _).trans hm)
    (Nat.succ_le_iff.mp ((le_max_right _ _).trans hm))

theorem profile_cover {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 0 ≤ q)
    (hq' : q ≤ n * unitMass n) :
    ∃ k : ℕ, ∃ r : ℝ, k < n ∧ 0 ≤ r ∧ r ≤ unitMass n ∧ q = k * unitMass n + r := by
  let a := unitMass n
  have ha : 0 < a := unitMass_pos n
  have hy : 0 ≤ q / a := div_nonneg hq ha.le
  have hqR : q / a ≤ n := (div_le_iff₀ ha).mpr hq'
  let k := min ⌊q / a⌋₊ (n - 1)
  have hk : k < n := (min_le_right _ _).trans_lt (by omega)
  have hkq : (k : ℝ) ≤ q / a := by
    exact (by exact_mod_cast min_le_left ⌊q / a⌋₊ (n - 1) :
      (k : ℝ) ≤ (⌊q / a⌋₊ : ℝ)).trans (Nat.floor_le hy)
  have hqk : q / a ≤ (k : ℝ) + 1 := by
    by_cases h : ⌊q / a⌋₊ ≤ n - 1
    · rw [show k = ⌊q / a⌋₊ by exact min_eq_left h]
      exact (Nat.lt_floor_add_one _).le
    · rw [show k = n - 1 by exact min_eq_right (le_of_not_ge h)]
      have hn' : (1 : ℕ) ≤ n := hn
      rw [Nat.cast_sub hn', Nat.cast_one, sub_add_cancel]
      exact hqR
  have hl := (le_div_iff₀ ha).mp hkq
  have hu := (div_le_iff₀ ha).mp hqk
  refine ⟨k, q - k * a, hk, sub_nonneg.mpr hl, ?_, by ring⟩
  linarith

theorem profile_approx {n k : ℕ} {r : ℝ} (hk : k < n) (hr : 0 ≤ r)
    (hr' : r ≤ unitMass n) :
    |profilePiece n k r - (1 - (k * unitMass n + r)) ^ 2| ≤ 2 * unitMass n := by
  let q := k * unitMass n + r
  let z := ((n : ℝ) - k) / n
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hk' : (k : ℝ) < n := by exact_mod_cast hk
  have hz0 : 0 ≤ z := div_nonneg (by linarith) hn.le
  have hz1 : z ≤ 1 := (div_le_one hn).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hq0 : 0 ≤ q := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (unitMass_pos n).le) hr
  have hq1 : q ≤ 1 := by
    dsimp [q]
    have hmul := mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ (n : ℝ) + 1 by linarith)
      (unitMass_pos n).le
    linarith [unitMass_mul n]
  have hd : z - (1 - q) = r - ((k : ℝ) / n) * unitMass n := by
    dsimp [z, q]
    field_simp
    nlinarith [congrArg (fun x : ℝ => (k : ℝ) * x) (unitMass_mul n)]
  have hfrac0 : 0 ≤ ((k : ℝ) / n) * unitMass n :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) hn.le) (unitMass_pos n).le
  have hfrac1 : ((k : ℝ) / n) * unitMass n ≤ unitMass n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      ((div_le_one hn).mpr hk'.le) (unitMass_pos n).le
  have hd' : |z - (1 - q)| ≤ unitMass n := by
    rw [hd]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff : profilePiece n k r - (1 - q) ^ 2 =
      (z - (1 - q)) * (1 - q) - z * r := by
    unfold profilePiece
    dsimp [z, q]
    ring
  change |profilePiece n k r - (1 - q) ^ 2| ≤ _
  rw [hdiff]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hz0, abs_of_nonneg hr,
    abs_of_nonneg (sub_nonneg.mpr hq1)]
  have h₁ : |z - (1 - q)| * (1 - q) ≤ unitMass n :=
    (mul_le_mul_of_nonneg_right hd' (sub_nonneg.mpr hq1)).trans
      (by nlinarith [mul_nonneg (unitMass_pos n).le hq0])
  have h₂ : z * r ≤ unitMass n :=
    (mul_le_mul_of_nonneg_right hz1 hr).trans (by simpa only [one_mul] using hr')
  linarith

noncomputable def goldenLoss : ℝ := (3 - Real.sqrt 5) / 2

theorem goldenLoss_properties :
    0 ≤ goldenLoss ∧ goldenLoss ≤ 1 / 2 ∧ (1 - goldenLoss) ^ 2 = goldenLoss := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hsn := Real.sqrt_nonneg 5
  unfold goldenLoss
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem goldenLoss_lower (q : ℝ) :
    goldenLoss ≤ max ((1 - q) ^ 2) q := by
  by_cases h : goldenLoss ≤ q
  · exact h.trans (le_max_right _ _)
  · have hh : (1 - goldenLoss) ^ 2 ≤ (1 - q) ^ 2 := by
      apply sq_le_sq'
      · linarith [goldenLoss_properties.2.1]
      · linarith
    exact (goldenLoss_properties.2.2 ▸ hh).trans (le_max_left _ _)

theorem prefixLimit_golden_bound {n : ℕ} (hn : 0 < n) :
    |prefixLimit n - goldenLoss| ≤ 2 * unitMass n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have half : (1 : ℝ) / 2 ≤ n * unitMass n := by
    unfold unitMass
    rw [mul_one_div]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hl : goldenLoss - 2 * unitMass n ≤ prefixLimit n := by
    apply le_csInf (prefixSet_nonempty n)
    rintro _ ⟨p, hp, rfl⟩
    by_cases hq : mass p n ≤ n * unitMass n
    · obtain ⟨k, r, hk, hr, hr', hmass⟩ := profile_cover hn (mass_nonneg hp) hq
      have hmin := (exact_profile_piece hk hr hr').2 ⟨p, hp, hmass, rfl⟩
      have he := (abs_le.mp (profile_approx hk hr hr')).1
      rw [← hmass] at he
      have hmax : max ((1 - mass p n) ^ 2) (mass p n) ≤
          max (loss p n) (mass p n) + 2 * unitMass n := by
        apply max_le
        · linarith [le_max_left (loss p n) (mass p n)]
        · linarith [le_max_right (loss p n) (mass p n), unitMass_pos n]
      linarith [(goldenLoss_lower (mass p n)).trans hmax]
    · have h := goldenLoss_properties.2.1.trans
        (half.trans ((le_of_not_ge hq).trans (le_max_right (loss p n) (mass p n))))
      linarith [unitMass_pos n]
  have hu : prefixLimit n ≤ goldenLoss + 2 * unitMass n := by
    obtain ⟨k, r, hk, hr, hr', hmass⟩ := profile_cover hn goldenLoss_properties.1
      (goldenLoss_properties.2.1.trans half)
    obtain ⟨p, hp, hpm, he⟩ := (exact_profile_piece hk hr hr').1
    have ha := (abs_le.mp (profile_approx hk hr hr')).2
    rw [← hmass, goldenLoss_properties.2.2] at ha
    have h := prefixLimit_le hp
    rw [← he, hpm, ← hmass] at h
    refine h.trans (max_le (by linarith) ?_)
    linarith [unitMass_pos n]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem prefixLimit_tendsto_golden :
    Tendsto prefixLimit atTop (𝓝 ((3 - Real.sqrt 5) / 2)) := by
  change Tendsto prefixLimit atTop (𝓝 goldenLoss)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have he : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hc := tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)
    convert hc.comp (tendsto_add_atTop_nat 1) using 1
    ext n
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ he
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [Real.dist_eq]
  have h := prefixLimit_golden_bound (Nat.succ_le_iff.mp hn)
  simpa only [unitMass, mul_one_div] using h

end BigMatchHorizons
