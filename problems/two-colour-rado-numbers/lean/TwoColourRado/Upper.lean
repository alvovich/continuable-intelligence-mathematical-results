import TwoColourRado.Statement

set_option autoImplicit false

namespace TwoColourRado

/-- A colouring of `1, …, q T` without solutions of `t + y = q z`, where the first term has the
colour of `q t`. -/
def Free (q T : ℕ) (C : ℕ → Bool) : Prop :=
  ∀ t y z : ℕ, 1 ≤ t → t ≤ T → 1 ≤ y → y ≤ q * T → t + y = q * z →
    ¬ (C (q * t) = C y ∧ C y = C z)

section Steps

variable {q T : ℕ} {C : ℕ → Bool} {c : Bool}

theorem Free.z (H : Free q T C) {t y z : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) (hy : 1 ≤ y)
    (hyT : y ≤ q * T) (h : t + y = q * z) (h1 : C (q * t) = c) (h2 : C y = c) : C z = !c := by
  have := H t y z ht htT hy hyT h
  rw [h1, h2] at this
  cases c <;> cases hz : C z <;> simp_all

theorem Free.y (H : Free q T C) {t y z : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) (hy : 1 ≤ y)
    (hyT : y ≤ q * T) (h : t + y = q * z) (h1 : C (q * t) = c) (h2 : C z = c) : C y = !c := by
  have := H t y z ht htT hy hyT h
  rw [h1, h2] at this
  cases c <;> cases hz : C y <;> simp_all

theorem Free.t (H : Free q T C) {t y z : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) (hy : 1 ≤ y)
    (hyT : y ≤ q * T) (h : t + y = q * z) (h1 : C y = c) (h2 : C z = c) : C (q * t) = !c := by
  have := H t y z ht htT hy hyT h
  rw [h1, h2] at this
  cases c <;> cases hz : C (q * t) <;> simp_all

/-- The colour of `q t` changes from `c` to the other colour when `t` grows by `q`. -/
def Change (q T : ℕ) (C : ℕ → Bool) (c : Bool) (t : ℕ) : Prop :=
  1 ≤ t ∧ t + q ≤ T ∧ C (q * t) = c ∧ C (q * (t + q)) = !c

theorem Change.step (H : Free q T C) {t z : ℕ} (h : Change q T C c t) (hz : t + 1 ≤ q * z)
    (hzT : z ≤ T) (hc : C z = c) : C (z + 1) = c := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hy : C (q * z - t) = !c :=
    H.y h1 (by omega) (by omega) ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left q hzT)) (by omega)
      h3 hc
  have := H.z (z := z + 1) (by omega) h2 (by omega)
    ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left q hzT))
    (by rw [mul_add, mul_one]; omega : t + q + (q * z - t) = q * (z + 1)) h4 hy
  simpa using this

theorem Change.up (H : Free q T C) {t z w : ℕ} (h : Change q T C c t) (hz : t + 1 ≤ q * z)
    (hc : C z = c) (hzw : z ≤ w) (hw : w ≤ T + 1) : C w = c := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hzw
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    have h1 : t + 1 ≤ q * (z + n) := hz.trans (Nat.mul_le_mul_left q (Nat.le_add_right z n))
    have h2 := ih (Nat.le_add_right z n) (by omega)
    exact h.step H (z := z + n) h1 (by omega) h2

/-- Without changes from `c` the colour `c` persists along a residue class. -/
theorem persist (hno : ∀ s, ¬ Change q T C c s) (i s : ℕ) (hs : 1 ≤ s) (hT : s + q * i ≤ T)
    (hc : C (q * s) = c) : C (q * (s + q * i)) = c := by
  induction i with
  | zero => simpa using hc
  | succ i ih =>
    have h1 : s + q * (i + 1) = s + q * i + q := by ring
    rw [h1] at hT ⊢
    have h2 := ih (by omega)
    by_contra h3
    refine hno (s + q * i) ⟨by omega, hT, h2, ?_⟩
    cases c <;> simp_all

/-- The other direction. -/
theorem persist' (hno : ∀ s, ¬ Change q T C (!c) s) (i s : ℕ) (hs : 1 ≤ s)
    (hT : s + q * i ≤ T) (hc : C (q * (s + q * i)) = c) : C (q * s) = c := by
  by_contra h
  have h1 : C (q * s) = !c := by
    cases c <;> simp_all
  have h2 := persist hno i s hs hT h1
  rw [h2] at hc
  cases c <;> simp_all

end Steps

/-- The parameters of the upper bound. -/
structure Param (q T J K : ℕ) : Prop where
  hq : 2 ≤ q
  hJ1 : 1 ≤ J
  hJT : q * J ≤ T
  hTJ : T + 1 ≤ q * (J + 1)
  hKT : q * K ≤ T + J
  hsum : J + K = q
  hJK : J ≤ K
  hKJ : K ≤ J + 1
  hqT : q ≤ T
  htwo : q + 1 ≤ T → 2 * q ≤ T + 1

section Main

variable {q T J K : ℕ} {C : ℕ → Bool}

theorem Param.J_lt (p : Param q T J K) : J < q := by
  have := p.hsum
  have := p.hJK
  have := p.hJ1
  omega

theorem Param.le_mul (p : Param q T J K) : T ≤ q * T :=
  Nat.le_mul_of_pos_left T (by have := p.hq; omega)

/-- A changing class: the facts about the first level `L` above `t` and the residue `y₀`. -/
theorem change_facts (p : Param q T J K) (H : Free q T C) {c : Bool} {t : ℕ}
    (h : Change q T C c t) : ∃ L y₀ : ℕ, t + y₀ = q * L ∧ 1 ≤ y₀ ∧ y₀ ≤ q ∧ 1 ≤ L ∧ L ≤ J ∧
      L = t / q + 1 ∧ C L = (!c) ∧ C y₀ = c := by
  have hq0 : 0 < q := by have := p.hq; omega
  have hT := h.2.1
  have hmod := Nat.div_add_mod t q
  have hlt := Nat.mod_lt t hq0
  have hLJ : t / q + 1 ≤ J := by
    have h1 : t < q * J := by
      have := p.hTJ
      rw [mul_add, mul_one] at this
      omega
    exact (Nat.div_lt_iff_lt_mul hq0).2 (by rw [mul_comm]; exact h1)
  obtain ⟨L, hL⟩ : ∃ L, L = t / q + 1 := ⟨_, rfl⟩
  rw [← hL] at hLJ
  have hqL : q * L = q * (t / q) + q := by rw [hL, mul_add, mul_one]
  have hL1 : 1 ≤ L := by
    rw [hL]
    exact Nat.le_add_left 1 _
  have hqL1 : q * (L + 1) = q * L + q := by rw [mul_add, mul_one]
  obtain ⟨y, hy⟩ : ∃ y, t + y = q * L := ⟨q * L - t, by omega⟩
  have hy1 : 1 ≤ y := by omega
  have hyq : y ≤ q := by omega
  have hJq := p.J_lt
  have ht1 := h.1
  have h2q := p.htwo (by omega)
  have hmul := p.le_mul
  have hTT : 2 * T ≤ q * T := Nat.mul_le_mul_right T p.hq
  -- two large numbers of colour `c` are impossible
  have hbad : ∀ z : ℕ, L ≤ z → z ≤ L + 1 → C z ≠ c := by
    intro z hz1 hz2 hc
    have htz : t + 1 ≤ q * z := by
      have := Nat.mul_le_mul_left q hz1
      omega
    have h1 := h.up H (w := L + 1) htz hc hz2 (by omega)
    have h2 := h.up H (w := y + q) htz hc (by omega) (by omega)
    have h3 := H.z (t := t) (y := y + q) (z := L + 1) ht1 (by omega) (by omega) (by omega)
      (by omega) h.2.2.1 h2
    rw [h1] at h3
    cases c <;> simp at h3
  have hCL : C L = !c := by
    have := hbad L le_rfl (by omega)
    cases c <;> simp_all
  refine ⟨L, y, hy, hy1, hyq, hL1, hLJ, hL, hCL, ?_⟩
  by_contra hyc
  have hy' : C y = !c := by
    cases c <;> simp_all
  have h3 := H.z (t := t + q) (y := y) (z := L + 1) (by omega) hT hy1 (by omega) (by omega)
    h.2.2.2 hy'
  exact hbad (L + 1) (by omega) le_rfl (by simpa using h3)

/-- Changes in both directions do not occur together. -/
theorem not_both (p : Param q T J K) (H : Free q T C) {c : Bool} {t₁ t₂ : ℕ}
    (h₁ : Change q T C c t₁) (h₂ : Change q T C (!c) t₂) : False := by
  have hJq := p.J_lt
  have hJT := p.hJT
  have hmul := p.le_mul
  have hq := p.hq
  have hJ1 := p.hJ1
  have hqT := p.hqT
  have key : ∀ d : Bool, ∀ t, Change q T C d t → C J = d → False := by
    intro d t h hd
    have htJ : t + 1 ≤ q * J := by
      have h1 := p.hTJ
      rw [mul_add, mul_one] at h1
      have := h.2.1
      omega
    have h2J : 2 * J ≤ q * J := Nat.mul_le_mul_right J hq
    have h1 := h.up H htJ hd (show J ≤ q * J - 1 by omega) (by omega)
    have h2 := H.t (t := 1) (z := J) le_rfl (by omega) (by omega : 1 ≤ q * J - 1)
      (by omega) (by omega) h1 hd
    have h3 := h.up H htJ hd (show J ≤ q * 1 by omega) (by omega)
    rw [h3] at h2
    cases d <;> simp at h2
  rcases Bool.eq_or_eq_not (C J) c with hc | hc
  · exact key c t₁ h₁ hc
  · exact key (!c) t₂ h₂ hc

variable (p : Param q T J K) (H : Free q T C) (h1 : C 1 = true)

include p H h1

/-- The colour of `q (q - 1)` is blue. -/
theorem blue_pred : C (q * (q - 1)) = false := by
  have hq := p.hq
  have := H.t (t := q - 1) (y := 1) (z := 1) (by omega) (by have := p.hqT; omega) le_rfl
    (by have := p.le_mul; have := p.hqT; omega) (by omega) h1 h1
  simpa using this

/-- No residue class changes from red to blue. -/
theorem no_change_true : ∀ t, ¬ Change q T C true t := by
  intro t h
  have hq := p.hq
  have hq0 : 0 < q := by omega
  have hno : ∀ s, ¬ Change q T C false s := fun s hs => not_both p H h hs
  obtain ⟨L, y₀, hsum, hy1, hyq, hL1, hLJ, hL, hCL, hCy⟩ := change_facts p H h
  have hmod := Nat.div_add_mod (t - 1) q
  have hlt := Nat.mod_lt (t - 1) hq0
  obtain ⟨r, hr⟩ : ∃ r, r = (t - 1) % q + 1 := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, i = (t - 1) / q := ⟨_, rfl⟩
  rw [← hi] at hmod
  have ht1 := h.1
  have htT := h.2.1
  have htr : t = r + q * i := by omega
  have hrP : C (q * r) = true := by
    refine persist' (c := true) (by simpa using hno) i r (by omega) (by omega) ?_
    rw [← htr]
    exact h.2.2.1
  have hmul := p.le_mul
  have hqT := p.hqT
  by_cases hrq : r = q
  · subst hrq
    have hqq : r * r ≤ r * T := Nat.mul_le_mul_left r hqT
    have h3 := H.z (t := r) (y := r * r) (z := r + 1) (by omega) hqT
      (Nat.mul_pos hq0 hq0) hqq (by ring) hrP hrP
    have hdiv : t / r = i + 1 := by
      rw [htr]
      rw [Nat.add_mul_div_left _ _ hq0, Nat.div_self hq0, add_comm]
    have hLi : L = i + 2 := by omega
    have hy0 : y₀ = r := by
      rw [hLi, htr] at hsum
      have : r * (i + 2) = r * i + 2 * r := by ring
      omega
    rw [hy0] at hCy
    have htq : t + 1 ≤ r * r := by
      have h4 := Nat.mul_le_mul_left r (show L ≤ r by have := p.J_lt; omega)
      omega
    have h4 := h.step H htq hqT hCy
    rw [h4] at h3
    simp at h3
  · have hrlt : r < q := by omega
    have hdiv : t / q = i := by
      rw [htr, Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt hrlt, zero_add]
    have hy0 : y₀ = q - r := by
      rw [hL, hdiv, htr, mul_add, mul_one] at hsum
      omega
    have h3 := H.y (t := r) (y := q - r) (z := 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) hrP h1
    rw [← hy0, hCy] at h3
    simp at h3

/-- If the class of zero is red, the numbers `q j + m` with `1 ≤ j, m ≤ J` are blue. -/
theorem blue_block (hq2 : C (q * q) = true) {j m : ℕ} (hj : 1 ≤ j) (hjJ : j ≤ J) (hm : 1 ≤ m)
    (hmJ : m ≤ J) : C (q * j + m) = false := by
  have hno := no_change_true p H h1
  have hq := p.hq
  have hJT := p.hJT
  have hclass : ∀ i, 1 ≤ i → i ≤ J → C (q * (q * i)) = true := by
    intro i hi hiJ
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    have h2 := Nat.mul_le_mul_left q hiJ
    have h3 : q + q * n = q * (n + 1) := by ring
    have := persist hno n q (by omega) (by omega) hq2
    rwa [h3] at this
  have h2 := Nat.mul_le_mul_left q hmJ
  have h3 := Nat.mul_le_mul_left q hjJ
  have h4 := H.z (t := q * m) (y := q * (q * j)) (z := q * j + m)
    (Nat.mul_pos (by omega) hm) (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hj))
    (Nat.mul_le_mul_left q (by omega)) (by ring) (hclass m hm hmJ) (hclass j hj hjJ)
  simpa using h4

/-- No residue class changes from blue to red. -/
theorem no_change_false : ∀ t, ¬ Change q T C false t := by
  intro t h
  have hno := no_change_true p H h1
  have hq := p.hq
  have hq0 : 0 < q := by omega
  have hJq := p.J_lt
  have hJ1 := p.hJ1
  have hJT := p.hJT
  have hmul := p.le_mul
  have hqT := p.hqT
  have hKT := p.hKT
  have hsumJK := p.hsum
  have hJK := p.hJK
  have hKJ := p.hKJ
  have h2q := p.htwo (by have := h.1; have := h.2.1; omega)
  obtain ⟨L, y₀, hsum, hy1, hyq, hL1, hLJ, hL, hCL, hCy⟩ := change_facts p H h
  have hup : ∀ z w : ℕ, L ≤ z → C z = false → z ≤ w → w ≤ T + 1 → C w = false := by
    intro z w hz hc hzw hw
    have h2 := Nat.mul_le_mul_left q hz
    exact h.up H (by omega) hc hzw hw
  -- `q` is blue
  have hCq : C q = false := by
    by_contra hc
    have hc' : C q = true := by simpa using hc
    have h2 := H.y (t := 1) (y := q - 1) (z := 1) le_rfl (by omega) (by omega) (by omega)
      (by omega) (by rw [mul_one]; exact hc') h1
    exact hc (hup (q - 1) q (by omega) (by simpa using h2) (by omega) (by omega))
  -- the class of zero is red
  have hq2 : C (q * q) = true := by
    by_contra hc
    have hc' : C (q * q) = false := by simpa using hc
    have h2 := H.z (t := q) (y := q * q) (z := q + 1) (by omega) hqT (Nat.mul_pos hq0 hq0)
      (Nat.mul_le_mul_left q hqT) (by ring) hc' hc'
    have h3 := hup q (q + 1) (by omega) hCq (by omega) (by omega)
    rw [h3] at h2
    simp at h2
  -- `J` is red
  have hCJ : C J = true := by
    by_contra hc
    have hc' : C J = false := by simpa using hc
    have hLJ' : L < J := by
      rcases Nat.lt_or_ge L J with h2 | h2
      · exact h2
      · have : L = J := by omega
        rw [this] at hCL
        rw [hCL] at hc'
        simp at hc'
    have h2 : q * (L + 1) ≤ q * J := Nat.mul_le_mul_left q hLJ'
    rw [mul_add, mul_one] at h2
    have ht := h.2.1
    have h3 := hup J (q * J - t) (by omega) hc' (by omega) (by omega)
    have h4 := H.z (t := t) (y := q * J - t) (z := J) h.1 (by omega) (by omega) (by omega)
      (by omega) h.2.2.1 h3
    rw [hc'] at h4
    simp at h4
  -- the least blue number above `J`
  have hex : ∃ w, J < w ∧ C w = false := ⟨q, hJq, hCq⟩
  obtain ⟨w, ⟨hJw, hCw⟩, hmin⟩ : ∃ w, (J < w ∧ C w = false) ∧
      ∀ z, J < z → z < w → C z = true := by
    classical
    refine ⟨Nat.find hex, Nat.find_spec hex, fun z hz hzw => ?_⟩
    by_contra hc
    exact Nat.find_min hex hzw ⟨hz, by simpa using hc⟩
  have hwq : w ≤ q := by
    by_contra hc
    have := hmin q hJq (by omega)
    rw [hCq] at this
    simp at this
  have hred : ∀ z, J ≤ z → z < w → C z = true := by
    intro z hz hzw
    rcases Nat.eq_or_lt_of_le hz with h2 | h2
    · rw [← h2]
      exact hCJ
    · exact hmin z h2 hzw
  -- blue elements of the class of `- J`
  obtain ⟨k₀, hk₀J, hk₀K, hk₀w, hk₀⟩ : ∃ k₀, J ≤ k₀ ∧ k₀ ≤ K ∧ k₀ < w ∧
      (k₀ = K ∨ k₀ + 1 = w) := by
    rcases Nat.lt_or_ge K w with h2 | h2
    · exact ⟨K, hJK, le_rfl, h2, Or.inl rfl⟩
    · exact ⟨w - 1, by omega, by omega, by omega, Or.inr (by omega)⟩
  have hqk : ∀ k, 1 ≤ k → J + 1 ≤ q * k := fun k hk => by
    have := Nat.mul_le_mul_left q hk
    omega
  have hkK : q * k₀ ≤ q * K := Nat.mul_le_mul_left q hk₀K
  have hQ0 : C (q * (q * k₀ - J)) = false := by
    have h2 := hqk k₀ (by omega)
    have h3 := H.t (t := q * k₀ - J) (y := J) (z := k₀) (by omega) (by omega) hJ1 (by omega)
      (by omega) hCJ (hred k₀ hk₀J hk₀w)
    simpa using h3
  have hQ : ∀ k, 1 ≤ k → k ≤ k₀ → C (q * (q * k - J)) = false := by
    intro k hk hkk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkk
    have h2 := hqk k hk
    have h3 : q * (k + n) - J = q * k - J + q * n := by
      rw [mul_add]
      omega
    rw [h3] at hQ0
    have h4 : q * (k + n) = q * k + q * n := mul_add _ _ _
    exact persist' (c := false) (by simpa using hno) n _ (by omega) (by omega) hQ0
  have hgreen : ∀ j k, 1 ≤ j → j ≤ J → 1 ≤ k → k ≤ k₀ → C (j + k) = true := by
    intro j k hj hjJ hk hkk
    have h2 := hqk k hk
    have h3 := blue_block p H h1 hq2 hj hjJ hJ1 (le_refl J)
    have h4 : q * k ≤ q * k₀ := Nat.mul_le_mul_left q hkk
    have h5 : q * j ≤ q * J := Nat.mul_le_mul_left q hjJ
    have hTT : 2 * T ≤ q * T := Nat.mul_le_mul_right T hq
    have h6 := H.z (t := q * k - J) (y := q * j + J) (z := j + k) (by omega) (by omega) (by omega)
      (by omega) (by rw [mul_add]; omega) (hQ k hk hkk) h3
    simpa using h6
  rcases hk₀ with h2 | h2
  · have h3 := hgreen J K hJ1 le_rfl (by omega) (by omega)
    rw [hsumJK, hCq] at h3
    simp at h3
  · have h3 := hgreen 1 k₀ le_rfl hJ1 (by omega) le_rfl
    rw [add_comm, h2, hCw] at h3
    simp at h3

/-- The class of zero is not red. -/
theorem not_red_zero : C (q * q) ≠ true := by
  intro hq2
  have hnoF := no_change_false p H h1
  have hq := p.hq
  have hJ1 := p.hJ1
  have hJT := p.hJT
  have hJq := p.J_lt
  have hmul := p.le_mul
  have hqT := p.hqT
  have hKT := p.hKT
  have hsumJK := p.hsum
  have hJK := p.hJK
  have hTT : 2 * T ≤ q * T := Nat.mul_le_mul_right T hq
  have hpred := blue_pred p H h1
  -- the class of `-1` is blue
  have hm1 : ∀ k, 1 ≤ k → k ≤ J → C (q * (q * k - 1)) = false := by
    intro k hk hkJ
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have h2 := Nat.mul_le_mul_left q hkJ
    have h3 : q * (n + 1) = q + q * n := by ring
    have h4 : q * (n + 1) - 1 = q - 1 + q * n := by omega
    rw [h4]
    exact persist hnoF n (q - 1) (by omega) (by omega) hpred
  have hsmall : ∀ j k, 1 ≤ j → j ≤ J → 1 ≤ k → k ≤ J → C (j + k) = true := by
    intro j k hj hjJ hk hkJ
    have h2 := Nat.mul_le_mul_left q hkJ
    have h3 := Nat.mul_le_mul_left q hjJ
    have h4 := Nat.mul_le_mul_left q hk
    have h5 := H.z (t := q * k - 1) (y := q * j + 1) (z := j + k) (by omega) (by omega) (by omega)
      (by omega) (by rw [mul_add]; omega) (hm1 k hk hkJ)
      (blue_block p H h1 hq2 hj hjJ le_rfl hJ1)
    simpa using h5
  have hCJ : C J = true := by
    rcases Nat.eq_or_lt_of_le hJ1 with h2 | h2
    · rw [← h2]
      exact h1
    · have := hsmall 1 (J - 1) le_rfl hJ1 (by omega) (by omega)
      rwa [show 1 + (J - 1) = J by omega] at this
  have hmJ : C (q * (q - J)) = false := by
    have h2 := H.t (t := q - J) (y := J) (z := 1) (by omega) (by omega) hJ1 (by omega) (by omega)
      hCJ h1
    simpa using h2
  have hmJk : ∀ k, 1 ≤ k → k ≤ K → C (q * (q * k - J)) = false := by
    intro k hk hkK
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have h2 := Nat.mul_le_mul_left q hkK
    have h3 : q * (n + 1) = q + q * n := by ring
    have h4 : q * (n + 1) - J = q - J + q * n := by omega
    rw [h4]
    exact persist hnoF n (q - J) (by omega) (by omega) hmJ
  have hCq : C q = true := by
    have h2 := Nat.mul_le_mul_left q (show 1 ≤ K by omega)
    have h3 := H.z (t := q * K - J) (y := q * J + J) (z := J + K) (by omega) (by omega) (by omega)
      (by omega) (by rw [mul_add]; omega) (hmJk K (by omega) le_rfl)
      (blue_block p H h1 hq2 hJ1 le_rfl hJ1 le_rfl)
    rw [hsumJK] at h3
    simpa using h3
  have h2 := H.z (t := q) (y := q) (z := 2) (by omega) hqT (by omega) (by omega) (by ring) hq2 hCq
  have h3 := hsmall 1 1 le_rfl hJ1 le_rfl hJ1
  rw [h3] at h2
  simp at h2

/-- The class of zero is not blue. -/
theorem not_blue_zero : C (q * q) ≠ false := by
  intro hq2
  have hnoT := no_change_true p H h1
  have hnoF := no_change_false p H h1
  have hq := p.hq
  have hq0 : 0 < q := by omega
  have hJ1 := p.hJ1
  have hJT := p.hJT
  have hJq := p.J_lt
  have hmul := p.le_mul
  have hqT := p.hqT
  have hKT := p.hKT
  have hsumJK := p.hsum
  have hJK := p.hJK
  have hKJ := p.hKJ
  have hTT : 2 * T ≤ q * T := Nat.mul_le_mul_right T hq
  have hpred := blue_pred p H h1
  have hzero : ∀ i, 1 ≤ i → i ≤ J → C (q * (q * i)) = false := by
    intro i hi hiJ
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    have h2 := Nat.mul_le_mul_left q hiJ
    have h3 : q + q * n = q * (n + 1) := by ring
    have := persist hnoF n q (by omega) (by omega) hq2
    rwa [h3] at this
  have hCq : C q = true := by
    have h2 := H.z (t := q) (y := q * (q - 1)) (z := q) (by omega) hqT
      (Nat.mul_pos hq0 (by omega)) (Nat.mul_le_mul_left q (by omega))
      (by
        obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        ring) hq2 hpred
    simpa using h2
  have hA : ∀ s m, 1 ≤ s → s ≤ T → 1 ≤ m → m ≤ J → C (q * s) = false → C (s + m) = true := by
    intro s m hs hsT hm hmJ hc
    have h2 := Nat.mul_le_mul_left q hmJ
    have h3 := Nat.mul_le_mul_left q hm
    have h4 := H.z (t := q * m) (y := q * s) (z := s + m) (by omega) (by omega)
      (Nat.mul_pos hq0 hs) (Nat.mul_le_mul_left q hsT) (by ring) (hzero m hm hmJ) hc
    simpa using h4
  -- the numbers `i` with `q i - 1 ≤ T` have red multiples
  have hmul_red : ∀ i, 1 ≤ i → q * i ≤ T + 1 → C (q * i) = true := by
    intro i hi hiT
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    have h3 : q * (n + 1) = q + q * n := by ring
    have h4 : C (q * (q - 1 + q * n)) = false :=
      persist hnoF n (q - 1) (by omega) (by omega) hpred
    have h5 := hA (q - 1 + q * n) 1 (by omega) (by omega) le_rfl hJ1 h4
    rwa [show q - 1 + q * n + 1 = q * (n + 1) by omega] at h5
  have hmul_red' : ∀ i, 1 ≤ i → i ≤ J → C (q * i) = true := fun i hi hiJ =>
    hmul_red i hi (by have := Nat.mul_le_mul_left q hiJ; omega)
  have hblue : ∀ i, 1 ≤ i → i ≤ J → C (q - i) = false := by
    intro i hi hiJ
    have h2 := H.y (t := i) (y := q - i) (z := 1) hi (by omega) (by omega) (by omega) (by omega)
      (hmul_red' i hi hiJ) h1
    simpa using h2
  have hall : ∀ n, 1 ≤ n → n + 2 ≤ q → C (q * n) = true := by
    have hstep : ∀ m i, 1 ≤ m → m ≤ J → 1 ≤ i → i ≤ J → 1 ≤ q - i - m →
        C (q * (q - i - m)) = true := by
      intro m i hm hmJ hi hiJ hpos
      have h2 := Nat.mul_le_mul_left q hmJ
      have h3 := Nat.mul_le_mul_left q hm
      have h4 := H.y (t := q * m) (y := q * (q - i - m)) (z := q - i) (by omega) (by omega)
        (Nat.mul_pos hq0 hpos) (Nat.mul_le_mul_left q (by omega))
        (by rw [← mul_add]; congr 1; omega) (hzero m hm hmJ) (hblue i hi hiJ)
      simpa using h4
    intro n hn hnq
    rcases Nat.lt_or_ge (q - n) (J + 2) with h2 | h2
    · have := hstep 1 (q - n - 1) le_rfl hJ1 (by omega) (by omega) (by omega)
      rwa [show q - (q - n - 1) - 1 = n by omega] at this
    · have := hstep (q - J - n) J (by omega) (by omega) hJ1 le_rfl (by omega)
      rwa [show q - J - (q - J - n) = n by omega] at this
  rcases Nat.eq_or_lt_of_le hJ1 with hJ | hJ
  · -- `J = 1`
    have hK : K = 1 ∨ K = 2 := by omega
    rcases hK with hK | hK
    · have hq' : q = 2 := by omega
      rw [hq'] at hpred hCq
      norm_num at hpred
      rw [hpred] at hCq
      simp at hCq
    · have hq' : q = 3 := by omega
      have h2 := hmul_red 2 (by omega) (by rw [hK] at hKT; omega)
      rw [hq'] at hpred h2
      norm_num at hpred h2
      rw [hpred] at h2
      simp at h2
  · have hP : ∀ k, 1 ≤ k → k ≤ K → C (q * (q * k - J)) = true := by
      intro k hk hkK
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      have h2 := Nat.mul_le_mul_left q hkK
      have h3 : q * (n + 1) = q + q * n := by ring
      have h4 : q * (n + 1) - J = q - J + q * n := by omega
      rw [h4]
      exact persist hnoT n (q - J) (by omega) (by omega) (hall (q - J) (by omega) (by omega))
    have h2 := Nat.mul_le_mul_left q (show 1 ≤ K by omega)
    have h3 := hA (q * J) J (by have := Nat.mul_pos hq0 hJ1; omega) hJT hJ1 le_rfl
      (hzero J hJ1 le_rfl)
    have h4 := H.z (t := q * K - J) (y := q * J + J) (z := J + K) (by omega) (by omega) (by omega)
      (by omega) (by rw [mul_add]; omega) (hP K (by omega) le_rfl) h3
    rw [hsumJK, hCq] at h4
    simp at h4

end Main

/-- There is no colouring without solutions. -/
theorem not_free {q T J K : ℕ} (p : Param q T J K) (C : ℕ → Bool) : ¬ Free q T C := by
  intro H
  wlog h1 : C 1 = true generalizing C
  · refine this (fun n => !C n) ?_ (by simpa using h1)
    intro t y z ht htT hy hyT h hc
    refine H t y z ht htT hy hyT h ?_
    simpa using hc
  · cases hq2 : C (q * q)
    · exact not_blue_zero p H h1 hq2
    · exact not_red_zero p H h1 hq2

end TwoColourRado
