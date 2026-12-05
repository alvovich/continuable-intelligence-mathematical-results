import StabRankGalois.Parts

set_option autoImplicit false

/-!
# The lower bound for four copies

No combination `a E + b O` of the even and the odd part of `T^{⊗ 4}` with `a, b ≠ 0` is a sum of two
multiples of stabilizer states.
-/

namespace StabRankGalois

open Matrix Complex

/-- The all-ones string. -/
def w4 : Bits 4 := fun _ => 1

lemma I_sq_ne {s : ℂ} (hs : s = 1 ∨ s = -1) : I ≠ s := by
  rcases hs with rfl | rfl
  · exact I_ne.1
  · exact I_ne.2

/-- A multiple of a stabilizer state does not agree with a nonzero multiple of the even part on
the even strings with one coordinate fixed. -/
lemma plane_ev {g : Bits 4 → ℂ} (hg : Good g) {a : ℂ} (ha : a ≠ 0) (j : Fin 4) (c : ZMod 2)
    (h : ∀ x, par x = 0 → x j = c → g x = a * ev x) : False := by
  have key : ∃ (y u y' : Bits 4) (k : ℕ), wt y = 2 * (2 * k) ∧ wt (y + u) = 2 * 1 ∧
      wt y' = 2 * 1 ∧ wt (y' + u) = 2 * 1 ∧ y j = c ∧ (y + u) j = c ∧ y' j = c ∧
      (y' + u) j = c := by
    refine ⟨fun _ => c, Pi.single (j + 1) 1 + Pi.single (j + 2) 1,
      (fun _ => c) + (Pi.single (j + 1) 1 + Pi.single (j + 3) 1), c.val, ?_⟩
    clear h
    revert j c
    decide
  obtain ⟨y, u, y', k, w1, w2, w3, w4, c1, c2, c3, c4⟩ := key
  have e1 := h y ((par_zero_iff _).2 ⟨_, w1⟩) c1
  have e2 := h (y + u) ((par_zero_iff _).2 ⟨_, w2⟩) c2
  have e3 := h y' ((par_zero_iff _).2 ⟨_, w3⟩) c3
  have e4 := h (y' + u) ((par_zero_iff _).2 ⟨_, w4⟩) c4
  rw [ev_even w1] at e1
  rw [ev_even w2, pow_one] at e2
  rw [ev_even w3, pow_one] at e3
  rw [ev_even w4, pow_one] at e4
  have hs : I ^ (2 * k) = 1 ∨ I ^ (2 * k) = -1 := by
    rw [pow_mul, I_sq]; exact neg_one_pow_eq_or ℂ k
  have haI : a * I ≠ 0 := mul_ne_zero ha I_ne_zero
  have e := hg.edge (x := y) (u := u)
    (by rw [e1]; exact mul_ne_zero ha (pow_ne_zero _ I_ne_zero)) (by rw [e2]; exact haI) y'
  rw [e1, e2, e3, e4] at e
  have haa : a * I * a ≠ 0 := mul_ne_zero haI ha
  rcases e with e | e
  · exact I_sq_ne hs (mul_left_cancel₀ haa (by linear_combination -e))
  · refine I_sq_ne (s := -I ^ (2 * k)) ?_ (mul_left_cancel₀ haa (by linear_combination e))
    rcases hs with hs | hs <;> rw [hs] <;> simp

/-- The same for the odd part. -/
lemma plane_od {g : Bits 4 → ℂ} (hg : Good g) {a : ℂ} (ha : a ≠ 0) (j : Fin 4) (c : ZMod 2)
    (h : ∀ x, par x = 1 → x j = c → g x = a * od x) : False := by
  have key : ∃ (y u y' : Bits 4) (k l : ℕ), wt y = 2 * k + 1 ∧ wt (y + u) = 2 * l + 1 ∧
      wt y' = 2 * l + 1 ∧ wt (y' + u) = 2 * l + 1 ∧ k + l = 1 ∧ y j = c ∧ (y + u) j = c ∧
      y' j = c ∧ (y' + u) j = c := by
    refine ⟨fun i => if i = j then c else c + 1, Pi.single (j + 1) 1 + Pi.single (j + 2) 1,
      (fun i => if i = j then c else c + 1) + (Pi.single (j + 1) 1 + Pi.single (j + 3) 1),
      (c + 1).val, c.val, ?_⟩
    clear h
    revert j c
    decide
  obtain ⟨y, u, y', k, l, w1, w2, w3, w4, hkl, c1, c2, c3, c4⟩ := key
  have e1 := h y ((par_one_iff _).2 ⟨_, w1⟩) c1
  have e2 := h (y + u) ((par_one_iff _).2 ⟨_, w2⟩) c2
  have e3 := h y' ((par_one_iff _).2 ⟨_, w3⟩) c3
  have e4 := h (y' + u) ((par_one_iff _).2 ⟨_, w4⟩) c4
  rw [od_odd w1] at e1
  rw [od_odd w2] at e2
  rw [od_odd w3] at e3
  rw [od_odd w4] at e4
  have e := hg.edge (x := y) (u := u)
    (by rw [e1]; exact mul_ne_zero ha (pow_ne_zero _ I_ne_zero))
    (by rw [e2]; exact mul_ne_zero ha (pow_ne_zero _ I_ne_zero)) y'
  rw [e1, e2, e3, e4] at e
  have haa : a * a ≠ 0 := mul_ne_zero ha ha
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : k = 1 ∧ l = 0 ∨ k = 0 ∧ l = 1 := by omega
  · rcases e with e | e
    · exact I_ne.1 (mul_left_cancel₀ haa (by linear_combination e))
    · exact I_ne.2 (mul_left_cancel₀ haa (by linear_combination e))
  · have haI : a * a * I ≠ 0 := mul_ne_zero haa I_ne_zero
    rcases e with e | e
    · exact I_ne.1 (mul_left_cancel₀ haI (by linear_combination -e))
    · exact I_ne.2 (mul_left_cancel₀ haI (by linear_combination e))

/-- A subspace of `𝔽₂⁴` which for every coordinate contains an even vector with bit one there
contains the all-ones vector. -/
lemma w4_mem (U : Submodule (ZMod 2) (Bits 4)) (h : ∀ j, ∃ d ∈ U, par d = 0 ∧ d j = 1) :
    w4 ∈ U := by
  by_contra hw
  obtain ⟨φ, hφ, hU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
  have hφU : ∀ d ∈ U, φ d = 0 := by
    intro d hd
    have : φ d ∈ U.map φ := Submodule.mem_map_of_mem hd
    rw [hU] at this
    exact this
  -- the coefficients of the functional
  obtain ⟨n, hn⟩ : ∃ n : Bits 4, ∀ x, φ x = n ⬝ᵥ x := by
    refine ⟨(dotProductEquiv (ZMod 2) (Fin 4)).symm φ, fun x => ?_⟩
    conv_lhs => rw [← (dotProductEquiv (ZMod 2) (Fin 4)).apply_symm_apply φ]
    rfl
  have hsum : n 0 + n 1 + n 2 + n 3 = 1 := by
    rw [hn] at hφ
    have : n ⬝ᵥ w4 = n 0 + n 1 + n 2 + n 3 := by
      simp [dotProduct, w4, Fin.sum_univ_four]
    rw [this] at hφ
    exact (zmod2_cases _).resolve_left hφ
  have hd : ∀ j, ∃ d : Bits 4, n 0 * d 0 + n 1 * d 1 + n 2 * d 2 + n 3 * d 3 = 0 ∧
      d 0 + d 1 + d 2 + d 3 = 0 ∧ d j = 1 := by
    intro j
    obtain ⟨d, hdU, hp, hj⟩ := h j
    refine ⟨d, ?_, ?_, hj⟩
    · have := hφU d hdU
      rw [hn] at this
      simpa [dotProduct, Fin.sum_univ_four] using this
    · simpa [par, Fin.sum_univ_four] using hp
  -- `n` has one or three nonzero coefficients
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, (∀ i, n i = if i = j then 1 else 0) ∨
      ∀ i, n i = if i = j then 0 else 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h0, h1, h2, h3⟩ := (⟨hcon 0, hcon 1, hcon 2, hcon 3⟩ : _ ∧ _ ∧ _ ∧ _)
    revert h0 h1 h2 h3
    simp only [Fin.exists_fin_succ, ne_eq]
    rcases zmod2_cases (n 0) with e0 | e0 <;> rcases zmod2_cases (n 1) with e1 | e1 <;>
      rcases zmod2_cases (n 2) with e2 | e2 <;> rcases zmod2_cases (n 3) with e3 | e3 <;>
      rw [e0, e1, e2, e3] at hsum <;>
      first
        | exact absurd hsum (by decide)
        | simp [e0, e1, e2, e3]
  obtain ⟨d, h1, h2, h3⟩ := hd j
  have e : ∑ i, n i * d i = 0 := by rw [Fin.sum_univ_four]; exact h1
  have e' : ∑ i, d i = 0 := by rw [Fin.sum_univ_four]; exact h2
  rcases hj with hj | hj
  · simp only [hj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
    rw [e] at h3
    exact zero_ne_one h3
  · have : ∑ i, n i * d i + d j = ∑ i, d i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ d (Finset.mem_univ j), hj j, if_pos rfl, zero_mul, zero_add,
        add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hj i, if_neg (Finset.ne_of_mem_erase hi), one_mul]
    rw [e, e', zero_add] at this
    rw [this] at h3
    exact zero_ne_one h3

/-- The factor of the even part under the translation by the all-ones string. -/
noncomputable def eps (x : Bits 4) : ℂ := if wt x = 2 then 1 else -1

/-- The factor of the odd part under the translation by the all-ones string. -/
noncomputable def del (x : Bits 4) : ℂ := if wt x = 1 then I else -I

lemma wt_add_w4 (x : Bits 4) : wt x + wt (x + w4) = 4 := by
  rw [wt, wt, ← Finset.sum_add_distrib]
  have : ∀ j ∈ Finset.univ, (x j).val + ((x + w4) j).val = 1 := by
    intro j _
    rw [Pi.add_apply, w4]
    rcases zmod2_cases (x j) with h | h <;> simp [h, val_one2, one_add_one2]
  rw [Finset.sum_congr rfl this]
  simp

lemma ev_add_w4 {x : Bits 4} (h : par x = 0) : ev (x + w4) = eps x * ev x ∧ ev x ≠ 0 := by
  obtain ⟨k, hk⟩ := (par_zero_iff x).1 h
  have h1 := wt_add_w4 x
  have h2 : wt (x + w4) = 2 * (2 - k) := by omega
  rw [ev_even hk, ev_even h2, eps, hk]
  refine ⟨?_, pow_ne_zero _ I_ne_zero⟩
  have : k ≤ 2 := by omega
  interval_cases k <;> simp

lemma od_add_w4 {x : Bits 4} (h : par x = 1) : od (x + w4) = del x * od x ∧ od x ≠ 0 := by
  obtain ⟨k, hk⟩ := (par_one_iff x).1 h
  have h1 := wt_add_w4 x
  have h2 : wt (x + w4) = 2 * (1 - k) + 1 := by omega
  rw [od_odd hk, od_odd h2, del, hk]
  refine ⟨?_, pow_ne_zero _ I_ne_zero⟩
  have : k ≤ 1 := by omega
  interval_cases k <;> simp

lemma eps_sq (x : Bits 4) : eps x ^ 2 = 1 := by unfold eps; split_ifs <;> simp

lemma del_sq (x : Bits 4) : del x ^ 2 = -1 := by unfold del; split_ifs <;> simp

/-- The factor of the even part is not a character times a fourth root of unity. -/
lemma eps_not_affine {μ s : ℂ} {v : Bits 4} (hμ : μ ^ 4 = 1) (hs : s ^ 2 = 1)
    (h : ∀ x, par x = 0 → μ * sgn (v ⬝ᵥ x) = s * eps x) : False := by
  have h0 := h 0 (by decide)
  have h1 := h ![1, 1, 0, 0] (by decide)
  have h2 := h ![1, 0, 1, 0] (by decide)
  have h3 := h (![1, 1, 0, 0] + ![1, 0, 1, 0]) (by decide)
  rw [dotProduct_zero, sgn_zero, eps, if_neg (by decide)] at h0
  rw [eps, if_pos (by decide)] at h1 h2 h3
  rw [dotProduct_add, sgn_add] at h3
  have q1 := sgn_sq (v ⬝ᵥ ![1, 1, 0, 0])
  have q2 := sgn_sq (v ⬝ᵥ ![1, 0, 1, 0])
  generalize sgn (v ⬝ᵥ ![1, 1, 0, 0]) = a at *
  generalize sgn (v ⬝ᵥ ![1, 0, 1, 0]) = b at *
  have e1 : (μ * 1) * (μ * a) * (μ * b) * (μ * (a * b)) = 1 := by
    calc _ = μ ^ 4 * a ^ 2 * b ^ 2 := by ring
      _ = 1 := by rw [hμ, q1, q2]; ring
  have e2 : (μ * 1) * (μ * a) * (μ * b) * (μ * (a * b)) = -1 := by
    rw [h0, h1, h2, h3]
    calc _ = -(s ^ 2) ^ 2 := by ring
      _ = -1 := by rw [hs]; ring
  rw [e1] at e2
  norm_num at e2

/-- The factor of the odd part is not a character times a fourth root of unity. -/
lemma del_not_affine {μ s : ℂ} {v : Bits 4} (hμ : μ ^ 4 = 1) (hs : s ^ 2 = 1)
    (h : ∀ x, par x = 1 → μ * sgn (v ⬝ᵥ x) = s * del x) : False := by
  have h0 := h ![1, 0, 0, 0] (by decide)
  have h1 := h ![0, 1, 0, 0] (by decide)
  have h2 := h ![0, 0, 1, 0] (by decide)
  have h3 := h (![1, 0, 0, 0] + ![0, 1, 0, 0] + ![0, 0, 1, 0]) (by decide)
  rw [del, if_pos (by decide)] at h0 h1 h2
  rw [del, if_neg (by decide), dotProduct_add, dotProduct_add, sgn_add, sgn_add] at h3
  have q0 := sgn_sq (v ⬝ᵥ ![1, 0, 0, 0])
  have q1 := sgn_sq (v ⬝ᵥ ![0, 1, 0, 0])
  have q2 := sgn_sq (v ⬝ᵥ ![0, 0, 1, 0])
  generalize sgn (v ⬝ᵥ ![1, 0, 0, 0]) = c at *
  generalize sgn (v ⬝ᵥ ![0, 1, 0, 0]) = a at *
  generalize sgn (v ⬝ᵥ ![0, 0, 1, 0]) = b at *
  have e1 : (μ * c) * (μ * a) * (μ * b) * (μ * (c * a * b)) = 1 := by
    calc _ = μ ^ 4 * c ^ 2 * a ^ 2 * b ^ 2 := by ring
      _ = 1 := by rw [hμ, q0, q1, q2]; ring
  have e2 : (μ * c) * (μ * a) * (μ * b) * (μ * (c * a * b)) = -1 := by
    rw [h0, h1, h2, h3]
    calc _ = -(s ^ 2) ^ 2 * (I ^ 2) ^ 2 := by ring
      _ = -1 := by rw [hs, I_sq]; ring
  rw [e1] at e2
  norm_num at e2

/-- What is used of a summand: translation by the all-ones string, and the propagation of full
support between the even and the odd strings. -/
lemma summand {f g : Bits 4 → ℂ} (hf : Good f) (hg : Good g) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hE : ∀ x, par x = 0 → f x + g x = a * ev x) (hO : ∀ x, par x = 1 → f x + g x = b * od x) :
    (∃ (μ : ℂ) (v : Bits 4), μ ^ 4 = 1 ∧ ∀ x, f (x + w4) = μ * sgn (v ⬝ᵥ x) * f x) ∧
      ((∀ x, par x = 0 → f x ≠ 0) → ∀ x, f x ≠ 0) ∧
      ((∀ x, par x = 1 → f x ≠ 0) → ∀ x, f x ≠ 0) := by
  obtain ⟨U, h1, h2⟩ := hf
  have exE : ∀ (j : Fin 4) (c : ZMod 2), ∃ x, par x = 0 ∧ x j = c ∧ f x ≠ 0 := by
    intro j c
    by_contra hcon
    push Not at hcon
    refine plane_ev hg ha j c fun x hx hj => ?_
    rw [← hE x hx, hcon x hx hj, zero_add]
  have exO : ∃ x, par x = 1 ∧ f x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine plane_od hg hb 0 0 fun x hx _ => ?_
    rw [← hO x hx, hcon x hx, zero_add]
  have prop : ∀ s : ZMod 2, (∀ x, par x = s → f x ≠ 0) → (∃ y, par y = s + 1 ∧ f y ≠ 0) →
      ∀ x, f x ≠ 0 := by
    rintro s hs ⟨y, hy, hy0⟩ x
    by_cases hx : par x = s
    · exact hs x hx
    have hx1 : par x = s + 1 := by
      have := zmod2_cases (par x + s)
      rcases this with e | e
      · exact absurd (CharTwo.add_eq_zero.mp e) hx
      · linear_combination e - CharTwo.add_self_eq_zero s
    have hp : par (Pi.single 0 s : Bits 4) = s := by simp [par]
    have hd : par (Pi.single 0 s + (x + y) : Bits 4) = s := by
      rw [par_add, par_add, hp, hx1, hy, CharTwo.add_self_eq_zero, add_zero]
    have hmem := h1 _ _ (hs _ hp) (hs _ hd)
    rw [← add_assoc, add_self_bits, zero_add] at hmem
    obtain ⟨μ, v, hμ, h⟩ := h2 _ hmem
    have e := h y
    rw [show y + (x + y) = x by rw [add_comm x y, ← add_assoc, add_self_bits, zero_add]] at e
    rw [e]
    have hμ0 : μ ≠ 0 := by rintro rfl; norm_num at hμ
    exact mul_ne_zero (mul_ne_zero hμ0 (sgn_ne_zero _)) hy0
  refine ⟨h2 _ (w4_mem U fun j => ?_), fun h => prop 0 h (by simpa using exO),
    fun h => prop 1 h ?_⟩
  · obtain ⟨x, hx, hxj, hx0⟩ := exE j 0
    obtain ⟨y, hy, hyj, hy0⟩ := exE j 1
    exact ⟨x + y, h1 x y hx0 hy0, by rw [par_add, hx, hy, add_zero],
      by rw [Pi.add_apply, hxj, hyj, zero_add]⟩
  · obtain ⟨x, hx, -, hx0⟩ := exE 0 0
    exact ⟨x, hx, hx0⟩

lemma char_sq {μ : ℂ} (v x : Bits 4) : (μ * sgn (v ⬝ᵥ x)) ^ 2 = μ ^ 2 := by
  rw [mul_pow, sgn_sq, mul_one]

lemma eq_or_neg {p q : ℂ} (h : p ^ 2 = q ^ 2) (hne : p ≠ q) : p = -q :=
  (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left hne

/-- **The heart of the bound for four copies.** -/
theorem not_two {f g : Bits 4 → ℂ} (hf : Good f) (hg : Good g) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ x, f x + g x = a * ev x + b * od x) : False := by
  have hE : ∀ x, par x = 0 → f x + g x = a * ev x := by
    intro x hx
    obtain ⟨k, hk⟩ := (par_zero_iff x).1 hx
    rw [h, od_even hk, mul_zero, add_zero]
  have hO : ∀ x, par x = 1 → f x + g x = b * od x := by
    intro x hx
    obtain ⟨k, hk⟩ := (par_one_iff x).1 hx
    rw [h, ev_odd hk, mul_zero, zero_add]
  obtain ⟨⟨μ, v, hμ, hfw⟩, fE, fO⟩ := summand hf hg ha hb hE hO
  obtain ⟨⟨ν, u, hν, hgw⟩, gE, gO⟩ := summand hg hf ha hb
    (fun x hx => by rw [add_comm]; exact hE x hx) (fun x hx => by rw [add_comm]; exact hO x hx)
  have pw : par w4 = 0 := by decide
  -- the two equations on the pair `x`, `x + w4`
  have relE : ∀ x, par x = 0 → (μ * sgn (v ⬝ᵥ x) - eps x) * f x
      + (ν * sgn (u ⬝ᵥ x) - eps x) * g x = 0 ∧ f x + g x ≠ 0 := by
    intro x hx
    obtain ⟨e1, e2⟩ := ev_add_w4 hx
    have e3 := hE (x + w4) (by rw [par_add, hx, pw, add_zero])
    rw [hfw, hgw, e1] at e3
    have e4 := hE x hx
    refine ⟨by linear_combination e3 - eps x * e4, ?_⟩
    rw [e4]
    exact mul_ne_zero ha e2
  have relO : ∀ x, par x = 1 → (μ * sgn (v ⬝ᵥ x) - del x) * f x
      + (ν * sgn (u ⬝ᵥ x) - del x) * g x = 0 ∧ f x + g x ≠ 0 := by
    intro x hx
    obtain ⟨e1, e2⟩ := od_add_w4 hx
    have e3 := hO (x + w4) (by rw [par_add, hx, pw, add_zero])
    rw [hfw, hgw, e1] at e3
    have e4 := hO x hx
    refine ⟨by linear_combination e3 - del x * e4, ?_⟩
    rw [e4]
    exact mul_ne_zero hb e2
  have left : ∀ {p q F G : ℂ}, p * F + q * G = 0 ∧ F + G ≠ 0 → p ≠ 0 → G ≠ 0 := by
    rintro p q F G ⟨e, hne⟩ hp rfl
    rw [mul_zero, add_zero] at e
    rw [(mul_eq_zero.mp e).resolve_left hp] at hne
    simp at hne
  have right : ∀ {p q F G : ℂ}, p * F + q * G = 0 ∧ F + G ≠ 0 → q ≠ 0 → F ≠ 0 := by
    rintro p q F G ⟨e, hne⟩ hq
    exact left (p := q) (q := p) ⟨by rw [add_comm]; exact e, by rwa [add_comm]⟩ hq
  have both : ∀ {p F G : ℂ}, p * F + p * G = 0 ∧ F + G ≠ 0 → p = 0 := by
    rintro p F G ⟨e, hne⟩
    rw [← mul_add] at e
    exact (mul_eq_zero.mp e).resolve_right hne
  have typ : ∀ {m : ℂ}, m ^ 4 = 1 → m ^ 2 = 1 ∨ m ^ 2 = -1 := by
    intro m hm
    have e : (m ^ 2) ^ 2 = 1 ^ 2 := by rw [← pow_mul, one_pow]; exact hm
    exact sq_eq_sq_iff_eq_or_eq_neg.mp e
  have n1 : (1 : ℂ) ≠ -1 := by norm_num
  -- a real factor differs from `del`, an imaginary one from `eps`
  have reO : ∀ {m : ℂ} (v x : Bits 4), m ^ 2 = 1 → m * sgn (v ⬝ᵥ x) - del x ≠ 0 := by
    intro m v x hm e
    have := char_sq (μ := m) v x
    rw [sub_eq_zero.mp e, del_sq, hm] at this
    exact n1 this.symm
  have imE : ∀ {m : ℂ} (v x : Bits 4), m ^ 2 = -1 → m * sgn (v ⬝ᵥ x) - eps x ≠ 0 := by
    intro m v x hm e
    have := char_sq (μ := m) v x
    rw [sub_eq_zero.mp e, eps_sq, hm] at this
    exact n1 this
  have reE : ∀ {m : ℂ} (v x : Bits 4), m ^ 2 = 1 → m * sgn (v ⬝ᵥ x) ≠ eps x →
      m * sgn (v ⬝ᵥ x) = -eps x := fun v x hm hne =>
    eq_or_neg (by rw [char_sq, hm, eps_sq]) hne
  have imO : ∀ {m : ℂ} (v x : Bits 4), m ^ 2 = -1 → m * sgn (v ⬝ᵥ x) ≠ del x →
      m * sgn (v ⬝ᵥ x) = -del x := fun v x hm hne =>
    eq_or_neg (by rw [char_sq, hm, del_sq]) hne
  rcases typ hμ with hμ2 | hμ2 <;> rcases typ hν with hν2 | hν2
  · -- both factors are real
    have f0 := fO fun x hx => right (relO x hx) (reO u x hν2)
    have g0 := gO fun x hx => left (relO x hx) (reO v x hμ2)
    refine eps_not_affine (v := v) hμ (one_pow 2) fun x hx => ?_
    rw [one_mul]
    by_contra hne
    have r := relE x hx
    have hne' : ν * sgn (u ⬝ᵥ x) ≠ eps x := by
      intro e
      rw [e, sub_self, zero_mul, add_zero] at r
      rcases mul_eq_zero.mp r.1 with e | e
      · exact hne (sub_eq_zero.mp e)
      · exact f0 x e
    rw [reE v x hμ2 hne, reE u x hν2 hne'] at r
    have := both r
    have e0 : eps x = 0 := by linear_combination (-1 / 2) * this
    have e1 := eps_sq x
    rw [e0] at e1
    norm_num at e1
  · -- the first is real, the second imaginary
    have g0 := gO fun x hx => left (relO x hx) (reO v x hμ2)
    refine eps_not_affine (v := v) hμ (s := -1) (by norm_num) fun x hx => ?_
    rw [neg_one_mul]
    refine reE v x hμ2 fun e => ?_
    have r := relE x hx
    rw [e, sub_self, zero_mul, zero_add] at r
    rcases mul_eq_zero.mp r.1 with e | e
    · exact imE u x hν2 e
    · exact g0 x e
  · -- the first is imaginary, the second real
    have f0 := fO fun x hx => right (relO x hx) (reO u x hν2)
    refine eps_not_affine (v := u) hν (s := -1) (by norm_num) fun x hx => ?_
    rw [neg_one_mul]
    refine reE u x hν2 fun e => ?_
    have r := relE x hx
    rw [e, sub_self, zero_mul, add_zero] at r
    rcases mul_eq_zero.mp r.1 with e | e
    · exact imE v x hμ2 e
    · exact f0 x e
  · -- both factors are imaginary
    have f0 := fE fun x hx => right (relE x hx) (imE u x hν2)
    refine del_not_affine (v := v) hμ (one_pow 2) fun x hx => ?_
    rw [one_mul]
    by_contra hne
    have r := relO x hx
    have hne' : ν * sgn (u ⬝ᵥ x) ≠ del x := by
      intro e
      rw [e, sub_self, zero_mul, add_zero] at r
      rcases mul_eq_zero.mp r.1 with e | e
      · exact hne (sub_eq_zero.mp e)
      · exact f0 x e
    rw [imO v x hμ2 hne, imO u x hν2 hne'] at r
    have := both r
    have e0 : del x = 0 := by linear_combination (-1 / 2) * this
    have e1 := del_sq x
    rw [e0] at e1
    norm_num at e1

/-- Four copies of `T` are not a combination of three stabilizer states. -/
theorem four_le {r : ℕ} (h : IsCombination (magic 4) r) : 4 ≤ r := by
  by_contra hr
  obtain ⟨g, hg, ⟨α, -, hE⟩, β, -, hO⟩ := exists_parts h (show r ≤ 3 by omega)
  simp only [Fin.sum_univ_three] at hE hO
  have notE : ∀ j c, ¬ ∀ x, ev x = c * g j x := by
    intro j c hj
    exact plane_ev ((hg j).smul c) one_ne_zero 0 0 fun x _ _ => by
      rw [hj, Pi.smul_apply, smul_eq_mul, one_mul]
  have notO : ∀ j c, ¬ ∀ x, od x = c * g j x := by
    intro j c hj
    exact plane_od ((hg j).smul c) one_ne_zero 0 0 fun x _ _ => by
      rw [hj, Pi.smul_apply, smul_eq_mul, one_mul]
  have p0 : β 0 = 0 ∨ α 0 = 0 := by
    by_contra hcon
    push Not at hcon
    refine not_two ((hg 1).smul (β 0 * α 1 - α 0 * β 1)) ((hg 2).smul (β 0 * α 2 - α 0 * β 2))
      hcon.1 (neg_ne_zero.mpr hcon.2) fun x => ?_
    rw [hE, hO, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have p1 : β 1 = 0 ∨ α 1 = 0 := by
    by_contra hcon
    push Not at hcon
    refine not_two ((hg 0).smul (β 1 * α 0 - α 1 * β 0)) ((hg 2).smul (β 1 * α 2 - α 1 * β 2))
      hcon.1 (neg_ne_zero.mpr hcon.2) fun x => ?_
    rw [hE, hO, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have p2 : β 2 = 0 ∨ α 2 = 0 := by
    by_contra hcon
    push Not at hcon
    refine not_two ((hg 0).smul (β 2 * α 0 - α 2 * β 0)) ((hg 1).smul (β 2 * α 1 - α 2 * β 1))
      hcon.1 (neg_ne_zero.mpr hcon.2) fun x => ?_
    rw [hE, hO, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  rcases p0 with e0 | e0 <;> rcases p1 with e1 | e1 <;> rcases p2 with e2 | e2 <;>
    simp only [e0, e1, e2, zero_mul, add_zero, zero_add] at hE hO
  · exact notO 0 0 fun x => by rw [hO, zero_mul]
  · exact notO 2 _ hO
  · exact notO 1 _ hO
  · exact notE 0 _ hE
  · exact notO 0 _ hO
  · exact notE 1 _ hE
  · exact notE 2 _ hE
  · exact notE 0 0 fun x => by rw [hE, zero_mul]

end StabRankGalois
