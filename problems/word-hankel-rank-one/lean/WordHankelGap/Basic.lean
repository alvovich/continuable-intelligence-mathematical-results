import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic

/-!
# Rank-one approximation of a two-letter word Hankel operator

The structured error is the square root of two, and the unrestricted error is one.
The bounded operators act on the full square-summable word space.
-/

namespace WordHankelGap

/-- A word over the two-letter alphabet. -/
abbrev Word := List Bool

/-- The full real square-summable word space. -/
abbrev Fock := lp (fun _ : Word => ℝ) 2

/-- A bounded operator on the word space. -/
abbrev Operator := Fock →L[ℝ] Fock

private abbrev a : Word := [false]
private abbrev b : Word := [true]
private abbrev ab : Word := [false, true]
private abbrev ba : Word := [true, false]

private instance : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩

/-- The unit vector at the given word. -/
noncomputable def basis (w : Word) : Fock := lp.single 2 w (1 : ℝ)

@[simp] private theorem basis_apply (u v : Word) :
    basis v u = if u = v then 1 else 0 := by
  simp [basis, lp.single_apply, Pi.single_apply]

@[simp] theorem norm_basis (w : Word) : ‖basis w‖ = 1 := by
  simp [basis]

private noncomputable def unit (u v : Word) : Operator :=
  (lp.singleContinuousLinearMap ℝ (fun _ : Word => ℝ) 2 u).comp
    (lp.evalCLM ℝ (fun _ : Word => ℝ) 2 v)

private theorem unit_apply (u v : Word) (x : Fock) (w : Word) :
    unit u v x w = if w = u then x v else 0 := by
  simp [unit, lp.evalCLM, lp.single_apply, Pi.single_apply]

/-- A coefficient is indexed by the row word followed by the column word. -/
def HasCoefficients (T : Operator) (g : Word → ℝ) : Prop :=
  ∀ u v, T (basis v) u = g (u ++ v)

/-- The rank bound uses the cardinal dimension, including infinite ranges. -/
def RankAtMostOne (T : Operator) : Prop :=
  Module.rank ℝ T.toLinearMap.range ≤ 1

private theorem rankAtMostOne_iff (T : Operator) :
    RankAtMostOne T ↔ ∃ y : Fock, ∀ x : Fock, ∃ c : ℝ, c • y = T x := by
  rw [RankAtMostOne, rank_submodule_le_one_iff']
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, fun x => Submodule.mem_span_singleton.mp (hy ⟨x, rfl⟩)⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, fun z ⟨x, hx⟩ => Submodule.mem_span_singleton.mpr
      ((hy x).imp fun _ h => h.trans hx)⟩

/-- The coefficient function of the example. -/
def series : Word → ℝ
  | [] => 1
  | [false, true] => 1
  | [true, false] => -1
  | _ => 0

/-- The example word Hankel operator. -/
noncomputable def hankel : Operator :=
  unit [] [] + unit [] ab - unit [] ba + unit ab [] - unit ba [] + unit a b - unit b a

/-- The one-state approximation supported at the empty word. -/
noncomputable def vacuum : Operator := unit [] []

/-- The vacuum approximation's coefficient function. -/
def vacuumSeries (w : Word) : ℝ := if w = [] then 1 else 0

private theorem hankel_apply (x : Fock) (w : Word) :
    hankel x w = if w = [] then x [] + x ab - x ba
      else if w = ab then x []
      else if w = ba then -x []
      else if w = a then x b
      else if w = b then -x a else 0 := by
  simp only [hankel, add_apply, sub_apply,
    lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply, unit_apply]
  by_cases h₀ : w = []
  · subst w
    simp [a, b, ab, ba]
  by_cases h₁ : w = ab
  · subst w
    simp [a, b, ab, ba]
  by_cases h₂ : w = ba
  · subst w
    simp [a, b, ba]
  by_cases h₃ : w = a
  · subst w
    simp [a, b]
  by_cases h₄ : w = b
  · subst w
    simp [a, b]
  simp [h₀, h₁, h₂, h₃, h₄]

/-- The bounded operator has the specified Hankel coefficients at every pair of words. -/
theorem hankel_coefficients : HasCoefficients hankel series := by
  intro u v
  rw [hankel_apply]
  simp only [basis_apply]
  rcases u with _ | ⟨i, u⟩
  · rcases v with _ | ⟨j, v⟩
    · simp [ab, ba, series]
    · rcases v with _ | ⟨k, v⟩
      · cases j <;> simp [ab, ba, series]
      · rcases v with _ | ⟨l, v⟩
        · cases j <;> cases k <;> simp [ab, ba, series]
        · cases j <;> cases k <;> simp [ab, ba, series]
  · rcases u with _ | ⟨k, u⟩
    · rcases v with _ | ⟨j, v⟩
      · cases i <;> simp [a, ab, ba, series]
      · rcases v with _ | ⟨l, v⟩
        · cases i <;> cases j <;> simp [a, b, ab, ba, series]
        · cases i <;> cases j <;> simp [a, b, ab, ba, series]
    · rcases u with _ | ⟨l, u⟩
      · rcases v with _ | ⟨j, v⟩
        · cases i <;> cases k <;> simp [a, b, ab, ba, series]
        · cases i <;> cases k <;> simp [a, b, ab, ba, series]
      · cases i <;> cases k <;> simp [a, b, ab, ba, series]

/-- The empty-word series defines the vacuum approximation on the entire space. -/
theorem vacuum_coefficients : HasCoefficients vacuum vacuumSeries := by
  intro u v
  by_cases hu : u = []
  · subst u
    simp [vacuum, unit_apply, vacuumSeries]
  · simp [vacuum, unit_apply, vacuumSeries, hu]

/-- The vacuum approximation has rank at most one. -/
theorem vacuum_rank : RankAtMostOne vacuum := by
  apply (rankAtMostOne_iff vacuum).mpr
  refine ⟨basis [], fun x => ⟨x [], ?_⟩⟩
  ext w
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basis_apply, vacuum, unit_apply]
  split <;> simp

private theorem coefficient_minor {T : Operator} (hr : RankAtMostOne T)
    (u u' v v' : Word) :
    T (basis v) u * T (basis v') u' = T (basis v') u * T (basis v) u' := by
  obtain ⟨z, hz⟩ := (rankAtMostOne_iff T).mp hr
  obtain ⟨c, hc⟩ := hz (basis v)
  obtain ⟨d, hd⟩ := hz (basis v')
  rw [← hc, ← hd]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- A bounded rank-at-most-one word Hankel operator has equal coefficients on
the two orders of concatenating any pair of words. -/
theorem coefficients_commute {T : Operator} {g : Word → ℝ}
    (hh : HasCoefficients T g) (hr : RankAtMostOne T) (u v : Word) :
    g (u ++ v) = g (v ++ u) := by
  by_cases h : g [] = 0
  · have zero (w : Word) : g w = 0 := by
      have hm := coefficient_minor hr [] w [] w
      simp only [HasCoefficients] at hh
      simp only [hh, List.nil_append, List.append_nil, h, zero_mul] at hm
      exact mul_self_eq_zero.mp hm.symm
    rw [zero (u ++ v), zero (v ++ u)]
  · apply mul_left_cancel₀ h
    have hm₁ := coefficient_minor hr [] u [] v
    have hm₂ := coefficient_minor hr [] v [] u
    simp only [HasCoefficients] at hh
    simp only [hh, List.nil_append, List.append_nil] at hm₁ hm₂
    exact hm₁.trans ((mul_comm _ _).trans hm₂.symm)

private def active : Finset Word := {[], a, b, ab, ba}

private theorem not_mem_active {w : Word} (hw : w ∉ active) :
    w ≠ [] ∧ w ≠ a ∧ w ≠ b ∧ w ≠ ab ∧ w ≠ ba := by
  simpa [active] using hw

private theorem sum_sq_le (x : Fock) (s : Finset Word) :
    (∑ w ∈ s, (x w) ^ 2) ≤ ‖x‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := (2 : ENNReal)) (by norm_num) x s
  simpa [Real.rpow_natCast, Real.norm_eq_abs, sq_abs] using h

private theorem norm_sq_of_support (x : Fock) (s : Finset Word)
    (h : ∀ w ∉ s, x w = 0) : ‖x‖ ^ 2 = ∑ w ∈ s, (x w) ^ 2 := by
  have hs := lp.norm_rpow_eq_tsum (p := (2 : ENNReal)) (by norm_num) x
  have heq : ‖x‖ ^ 2 = ∑' w, (x w) ^ 2 := by
    simpa [Real.rpow_natCast, Real.norm_eq_abs, sq_abs] using hs
  rw [heq, tsum_eq_sum]
  intro w hw
  simp [h w hw]

private theorem sum_active (x : Fock) :
    (∑ w ∈ active, (x w) ^ 2) = (x []) ^ 2 + (x a) ^ 2 + (x b) ^ 2 + (x ab) ^ 2 +
      (x ba) ^ 2 := by
  simp [active, a, b, ab, ba, Finset.sum_insert]
  ring

/-- No rank-at-most-one word Hankel competitor has error below the square root of two. -/
theorem structured_lower {T : Operator} {g : Word → ℝ}
    (hh : HasCoefficients T g) (hr : RankAtMostOne T) : Real.sqrt 2 ≤ ‖hankel - T‖ := by
  let x := (hankel - T) (basis [])
  have hab : x ab = 1 - g ab := by
    change hankel (basis []) ab - T (basis []) ab = _
    rw [hankel_coefficients ab [], hh ab []]
    rfl
  have hba : x ba = -1 - g ba := by
    change hankel (basis []) ba - T (basis []) ba = _
    rw [hankel_coefficients ba [], hh ba []]
    rfl
  have h' : (x ab) ^ 2 + (x ba) ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa [Finset.sum_insert, ab, ba] using sum_sq_le x {ab, ba}
  have hcomm : g ab = g ba := coefficients_commute hh hr a b
  rw [hab, hba, hcomm] at h'
  have hnorm : ‖x‖ ≤ ‖hankel - T‖ := by
    simpa [x] using (hankel - T).le_opNorm (basis [])
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnormSq := pow_le_pow_left₀ (norm_nonneg x) hnorm 2
  have hfinal : (Real.sqrt 2) ^ 2 ≤ ‖hankel - T‖ ^ 2 := by
    rw [hs]
    nlinarith [sq_nonneg (g ba)]
  exact (sq_le_sq₀ (Real.sqrt_nonneg 2) (norm_nonneg _)).mp hfinal

private theorem vacuum_error_apply (x : Fock) (w : Word) :
    (hankel - vacuum) x w = if w = [] then x ab - x ba
      else if w = ab then x []
      else if w = ba then -x []
      else if w = a then x b
      else if w = b then -x a else 0 := by
  simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply,
    hankel_apply, vacuum, unit_apply]
  by_cases h : w = []
  · simp [h]
    ring
  · simp [h]

/-- The one-state approximation attains the structured lower bound. -/
theorem vacuum_error : ‖hankel - vacuum‖ = Real.sqrt 2 := by
  apply le_antisymm _ (structured_lower vacuum_coefficients vacuum_rank)
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2)
  intro x
  have hsum := sum_sq_le x active
  rw [sum_active] at hsum
  have h := norm_sq_of_support ((hankel - vacuum) x) active (by
    intro w hw
    rw [vacuum_error_apply]
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := not_mem_active hw
    simp [h₀, h₁, h₂, h₃, h₄])
  rw [sum_active] at h
  simp only [vacuum_error_apply] at h
  norm_num [a, b, ab, ba, List.cons_ne_nil, List.cons.injEq] at h
  change _ = (x ab - x ba) ^ 2 + (x b) ^ 2 + (x a) ^ 2 + (x []) ^ 2 +
    (x []) ^ 2 at h
  have hsq : (Real.sqrt 2 * ‖x‖) ^ 2 = 2 * ‖x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hle : ‖(hankel - vacuum) x‖ ^ 2 ≤ (Real.sqrt 2 * ‖x‖) ^ 2 := by
    change ‖hankel x - vacuum x‖ ^ 2 ≤ _
    rw [hsq]
    nlinarith [sq_nonneg (x ab + x ba), sq_nonneg (x a), sq_nonneg (x b)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hle

private noncomputable def letters (p q : ℝ) : Fock := p • basis a + q • basis b

private theorem letters_apply (p q : ℝ) (w : Word) :
    letters p q w = if w = a then p else if w = b then q else 0 := by
  simp only [letters, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, basis_apply]
  by_cases ha : w = a
  · subst w
    simp [a, b]
  · by_cases hb : w = b <;> simp [ha, hb]

private theorem letters_norm_sq (p q : ℝ) : ‖letters p q‖ ^ 2 = p ^ 2 + q ^ 2 := by
  rw [norm_sq_of_support (letters p q) {a, b}]
  · simp [Finset.sum_insert, letters_apply, a, b]
  · intro w hw
    have ha : w ≠ a := fun h => hw (by simp [h])
    have hb : w ≠ b := fun h => hw (by simp [h])
    simp [letters_apply, ha, hb]

private theorem hankel_letters (p q : ℝ) :
    hankel (letters p q) = letters q (-p) := by
  ext w
  simp only [hankel_apply, letters_apply]
  by_cases h₀ : w = []
  · subst w
    simp [a, b, ab, ba]
  by_cases h₁ : w = ab
  · subst w
    simp [a, b, ab]
  by_cases h₂ : w = ba
  · subst w
    simp [a, b, ba]
  by_cases h₃ : w = a
  · subst w
    simp [a, b]
  by_cases h₄ : w = b
  · subst w
    simp [a, b]
  simp [h₀, h₁, h₂, h₃, h₄]

private theorem hankel_letters_norm (p q : ℝ) :
    ‖hankel (letters p q)‖ = ‖letters p q‖ := by
  rw [hankel_letters]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [letters_norm_sq, letters_norm_sq]
  ring

/-- No bounded rank-at-most-one operator has error below one. -/
theorem unrestricted_lower {T : Operator} (hr : RankAtMostOne T) : 1 ≤ ‖hankel - T‖ := by
  obtain ⟨y, hy⟩ := (rankAtMostOne_iff T).mp hr
  obtain ⟨c, hc⟩ := hy (basis a)
  obtain ⟨d, hd⟩ := hy (basis b)
  have hbound (p q : ℝ) (hker : T (letters p q) = 0) (hnz : letters p q ≠ 0) :
      1 ≤ ‖hankel - T‖ := by
    have h := (hankel - T).le_opNorm (letters p q)
    rw [sub_apply, hker, sub_zero, hankel_letters_norm] at h
    exact (le_of_mul_le_mul_right (by simpa using h) (norm_pos_iff.mpr hnz))
  by_cases h : c = 0
  · apply hbound 1 0
    · simp [letters, ← hc, h]
    · simp [letters, show basis a ≠ 0 from fun hz => by
        simpa [hz] using (norm_basis a)]
  · apply hbound d (-c)
    · simp only [letters, map_add, map_smul, ← hc, ← hd, smul_smul, neg_mul]
      rw [mul_comm d c, neg_smul, add_neg_cancel]
    · intro hz
      have he := congrArg (fun x : Fock => x b) hz
      exact h (by simpa [letters_apply, a, b] using he)

private noncomputable def eval (w : Word) : Fock →L[ℝ] ℝ :=
  lp.evalCLM ℝ (fun _ : Word => ℝ) 2 w

private noncomputable def dominant : Fock := (2 : ℝ) • basis [] + basis ab - basis ba

/-- The rank-one bounded map given by the dominant eigenspace of the example. -/
noncomputable def spectralApprox : Operator :=
  ((1 / 3 : ℝ) • ((2 : ℝ) • eval [] + eval ab - eval ba)).smulRight dominant

private theorem spectralApprox_smul (x : Fock) :
    spectralApprox x = ((2 * x [] + x ab - x ba) / 3) • dominant := by
  simp only [spectralApprox, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul, add_apply, sub_apply]
  change ((1 / 3 : ℝ) * (2 * x [] + x ab - x ba)) • dominant = _
  congr 1
  ring

/-- The unrestricted competitor has rank at most one. -/
theorem spectralApprox_rank : RankAtMostOne spectralApprox :=
  (rankAtMostOne_iff spectralApprox).mpr ⟨dominant, fun x => ⟨_, (spectralApprox_smul x).symm⟩⟩

private theorem spectral_error_apply (x : Fock) (w : Word) :
    (hankel - spectralApprox) x w =
      let t := (-x [] + x ab - x ba) / 3
      if w = [] then t
      else if w = ab then -t
      else if w = ba then t
      else if w = a then x b
      else if w = b then -x a else 0 := by
  simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply, spectralApprox_smul, dominant,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_add, Pi.add_apply, basis_apply,
    hankel_apply]
  by_cases h₀ : w = []
  · subst w
    simp [ab, ba]
    ring
  by_cases h₁ : w = ab
  · subst w
    simp [ab, ba]
    ring
  by_cases h₂ : w = ba
  · subst w
    simp [ab, ba]
    ring
  simp [h₀, h₁, h₂]

/-- The rank-one spectral approximation attains unrestricted error one. -/
theorem spectralApprox_error : ‖hankel - spectralApprox‖ = 1 := by
  apply le_antisymm _ (unrestricted_lower spectralApprox_rank)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have hsum := sum_sq_le x active
  rw [sum_active] at hsum
  have h := norm_sq_of_support ((hankel - spectralApprox) x) active (by
    intro w hw
    rw [spectral_error_apply]
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := not_mem_active hw
    simp [h₀, h₁, h₂, h₃, h₄])
  rw [sum_active] at h
  simp only [spectral_error_apply] at h
  norm_num [a, b, ab, ba, List.cons_ne_nil, List.cons.injEq] at h
  have hle : ‖(hankel - spectralApprox) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    change ‖hankel x - spectralApprox x‖ ^ 2 ≤ _
    nlinarith [sq_nonneg (x [] + x ab), sq_nonneg (x [] - x ba), sq_nonneg (x ab + x ba)]
  rw [one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

/-- The attained minimum among all bounded rank-at-most-one word Hankel operators. -/
theorem structured_optimum :
    IsLeast {r : ℝ | ∃ T : Operator, (∃ g : Word → ℝ, HasCoefficients T g) ∧
      RankAtMostOne T ∧ ‖hankel - T‖ = r} (Real.sqrt 2) := by
  refine ⟨⟨vacuum, ⟨vacuumSeries, vacuum_coefficients⟩, vacuum_rank, vacuum_error⟩, ?_⟩
  rintro r ⟨T, ⟨g, hg⟩, hRank, rfl⟩
  exact structured_lower hg hRank

/-- The attained minimum among all bounded rank-at-most-one operators. -/
theorem unrestricted_optimum :
    IsLeast {r : ℝ | ∃ T : Operator, RankAtMostOne T ∧ ‖hankel - T‖ = r} 1 := by
  refine ⟨⟨spectralApprox, spectralApprox_rank, spectralApprox_error⟩, ?_⟩
  rintro r ⟨T, hRank, rfl⟩
  exact unrestricted_lower hRank

/-- The two attained errors are strictly separated. -/
theorem gap_strict : (1 : ℝ) < Real.sqrt 2 :=
  (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

end WordHankelGap
