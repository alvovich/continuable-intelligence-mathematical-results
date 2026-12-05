import PauliLayers.Upper

/-! # The exact T-count and T-depth of layered words -/

set_option autoImplicit false

namespace PauliLayers

open Matrix Complex

variable {n : ℕ}

theorem tLayer_conj (j : Fin n) (X : Matrix (Index n) (Index n) ℂ) :
    (tLayer {j})ᴴ * X * tLayer {j} = (rot (zl j, 1))ᴴ * X * rot (zl j, 1) := by
  have h : star (exp (-(I * ((Real.pi : ℂ) / 8)))) * exp (-(I * ((Real.pi : ℂ) / 8))) = 1 := by
    rw [mul_comm, phase_mul_star]
  rw [rot_zl, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, h, one_smul]

/-- Conjugation by a Clifford unitary does not change the denominator exponent. -/
theorem clifford_lat {C : Matrix (Index n) (Index n) ℂ} (hC : IsClifford C) {k : ℕ}
    {X : Matrix (Index n) (Index n) ℂ} (hX : X ∈ Lat n k) : Cᴴ * X * C ∈ Lat n k := by
  obtain ⟨c, rfl⟩ := hX
  have h : ∀ q, ∃ e : Label n → ℤ√2, Cᴴ * pauli q * C = vec 0 e := by
    intro q
    obtain ⟨p, s, hp⟩ := (isClifford_conjTranspose hC).2 q
    rw [conjTranspose_conjTranspose] at hp
    refine ⟨fun r => ((s : ℤ) : ℤ√2) * (Pi.single p 1 : Label n → ℤ√2) r, ?_⟩
    rw [hp, vec, Finset.sum_eq_single p]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp
  choose e he using h
  rw [conj_vec C k 0 e he c]
  exact ⟨_, rfl⟩

theorem tGate_lat (j : Fin n) {k : ℕ} {X : Matrix (Index n) (Index n) ℂ} (hX : X ∈ Lat n k) :
    (tLayer {j})ᴴ * X * tLayer {j} ∈ Lat n (k + 1) := by
  obtain ⟨c, rfl⟩ := hX
  obtain ⟨c', hc', -⟩ := conj_rot_step (zl j, 1) k c
  rw [tLayer_conj, hc']
  exact ⟨_, rfl⟩

/-- The same for the conjugation in the other order. -/
theorem tGate_lat' (j : Fin n) {k : ℕ} {X : Matrix (Index n) (Index n) ℂ} (hX : X ∈ Lat n k) :
    tLayer {j} * X * (tLayer {j})ᴴ ∈ Lat n (k + 1) := by
  have h1 : tLayer {j} * X * (tLayer {j})ᴴ =
      (rot (zl j, (-1 : ℤˣ)))ᴴ * X * rot (zl j, (-1 : ℤˣ)) := by
    have h : exp (-(I * ((Real.pi : ℂ) / 8))) * star (exp (-(I * ((Real.pi : ℂ) / 8)))) = 1 :=
      phase_mul_star
    have h2 : rot (zl j, (-1 : ℤˣ)) = (rot (zl j, 1))ᴴ := by rw [rot_conjTranspose]
    rw [h2, conjTranspose_conjTranspose, rot_zl, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, h, one_smul]
  obtain ⟨c, rfl⟩ := hX
  obtain ⟨c', hc', -⟩ := conj_rot_step (zl j, (-1 : ℤˣ)) k c
  rw [h1, hc']
  exact ⟨_, rfl⟩

/-- The denominator exponent is at most the number of gates `T` (both orders of conjugation). -/
theorem tCircuit_lat {m : ℕ} {U : Matrix (Index n) (Index n) ℂ} (h : TCircuit m U) :
    ∀ {k : ℕ} {X : Matrix (Index n) (Index n) ℂ}, X ∈ Lat n k → Uᴴ * X * U ∈ Lat n (k + m) := by
  induction h with
  | clifford hC => exact fun hX => clifford_lat hC hX
  | @gate m U C j _ hC ih =>
    intro k X hX
    have h1 : (U * tLayer {j} * C)ᴴ * X * (U * tLayer {j} * C) =
        Cᴴ * ((tLayer {j})ᴴ * (Uᴴ * X * U) * tLayer {j}) * C := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      noncomm_ring
    rw [h1]
    exact clifford_lat hC (tGate_lat j (ih hX))

theorem tCircuit_lat' {m : ℕ} {U : Matrix (Index n) (Index n) ℂ} (h : TCircuit m U) :
    ∀ {k : ℕ} {X : Matrix (Index n) (Index n) ℂ}, X ∈ Lat n k → U * X * Uᴴ ∈ Lat n (k + m) := by
  have hcl : ∀ {C : Matrix (Index n) (Index n) ℂ}, IsClifford C → ∀ {k : ℕ}
      {X : Matrix (Index n) (Index n) ℂ}, X ∈ Lat n k → C * X * Cᴴ ∈ Lat n k := by
    intro C hC k X hX
    have := clifford_lat (isClifford_conjTranspose hC) hX
    rwa [conjTranspose_conjTranspose] at this
  induction h with
  | clifford hC => exact fun hX => hcl hC hX
  | @gate m U C j _ hC ih =>
    intro k X hX
    have h1 : (U * tLayer {j} * C) * X * (U * tLayer {j} * C)ᴴ =
        U * (tLayer {j} * (C * X * Cᴴ) * (tLayer {j})ᴴ) * Uᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      noncomm_ring
    rw [h1, show k + (m + 1) = k + 1 + m by omega]
    exact ih (tGate_lat' j (hcl hC hX))

theorem pauli_mem_lat (q : Label n) : pauli q ∈ Lat n 0 := ⟨_, vec_single q⟩

/-- The action of a list of rotations on Pauli operators, with the residues. -/
theorem conj_list (l : List (Label n × ℤˣ)) : ∀ (k : ℕ) (c : Label n → ℤ√2),
    ∃ c' : Label n → ℤ√2,
      ((l.map rot).prod)ᴴ * vec k c * (l.map rot).prod = vec (k + l.length) c' ∧
      (fun r => res (c' r)) = run l fun r => res (c r) := by
  induction l with
  | nil => intro k c; exact ⟨c, by simp, rfl⟩
  | cons a l ih =>
    intro k c
    obtain ⟨c₁, h₁, hr₁⟩ := conj_rot_step a k c
    obtain ⟨c', h', hr'⟩ := ih (k + 1) c₁
    refine ⟨c', ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul, List.length_cons,
        show k + (l.length + 1) = k + 1 + l.length by omega, ← h', ← h₁]
      noncomm_ring
    · rw [hr', hr₁, run_cons]

theorem res_single (q : Label n) :
    (fun r => res ((Pi.single q 1 : Label n → ℤ√2) r)) = Pi.single q 1 := by
  funext r
  by_cases h : r = q
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- A list with a nonzero residue has the exact denominator exponent. -/
theorem list_exponent {l : List (Label n × ℤˣ)} {q : Label n} (h : run l (Pi.single q 1) ≠ 0)
    {m : ℕ} (hm : ((l.map rot).prod)ᴴ * pauli q * (l.map rot).prod ∈ Lat n m) : l.length ≤ m := by
  obtain ⟨c', h', hr'⟩ := conj_list l 0 (Pi.single q 1)
  rw [vec_single, zero_add] at h'
  rw [h'] at hm
  rw [res_single] at hr'
  obtain ⟨r, hr⟩ := Function.ne_iff.1 h
  have h1 : res (c' r) = run l (Pi.single q 1) r := congrFun hr' r
  exact not_mem_lat c' (q := r) (by rw [h1]; exact hr) hm

theorem run_map_sign (l : List (Label n × ℤˣ)) : ∀ v : Label n → ZMod 2,
    run (l.map fun a => (a.1, -a.2)) v = run l v := by
  induction l with
  | nil => intro v; rfl
  | cons a l ih => intro v; rw [List.map_cons, run_cons, run_cons, ih]

theorem conjTranspose_prod_rot (l : List (Label n × ℤˣ)) :
    ((l.map rot).prod)ᴴ = ((l.reverse.map fun a => (a.1, -a.2)).map rot).prod := by
  rw [Matrix.conjTranspose_list_prod, List.map_map, List.map_map, List.map_reverse]
  congr 2
  refine List.map_congr_left fun a _ => ?_
  simp [rot_conjTranspose]

theorem isLayer_reverse {L : List (Label n × ℤˣ)} (h : IsLayer L) : IsLayer L.reverse := by
  refine ⟨fun a ha b hb => h.1 a (List.mem_reverse.1 ha) b (List.mem_reverse.1 hb), ?_⟩
  let f : Fin L.reverse.length → Fin L.length := fun i =>
    ⟨L.length - 1 - i.1, by have := i.2.trans_eq List.length_reverse; omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    have h1 := i.2.trans_eq List.length_reverse
    have h2 := j.2.trans_eq List.length_reverse
    have h3 : L.length - 1 - i.1 = L.length - 1 - j.1 := congrArg Fin.val hij
    exact Fin.ext (by omega)
  have := h.2.comp f hf
  convert this using 1
  funext i
  simp only [Function.comp, List.get_eq_getElem, List.getElem_reverse, f]

theorem layerSpan_reverse (L : List (Label n × ℤˣ)) : layerSpan L.reverse = layerSpan L := by
  simp [layerSpan]

theorem isLayered_map_reverse {w : Word n} (h : IsLayered w) : IsLayered (w.map List.reverse) := by
  refine ⟨?_, ?_⟩
  · intro L hL
    obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hL
    exact isLayer_reverse (h.1 M hM)
  · rw [List.isChain_map]
    refine h.2.imp ?_
    intro L L' hLL q hq hq0
    rw [layerSpan_reverse] at hq
    obtain ⟨a, ha, h⟩ := hLL q hq hq0
    exact ⟨a, List.mem_reverse.2 ha, h⟩

/-- The lower bound for the T-count. -/
theorem le_of_tCircuit (w : Word n) (hw : IsLayered w ∨ IsLayered w.reverse) {m : ℕ}
    (h : TCircuit m (wordUnitary w)) : w.flatten.length ≤ m := by
  rcases hw with hw | hw
  · obtain ⟨q, hq⟩ := run_layered_ne_zero hw
    refine list_exponent hq ?_
    have := tCircuit_lat h (pauli_mem_lat q)
    rwa [zero_add] at this
  · obtain ⟨q, hq⟩ := run_layered_ne_zero (isLayered_map_reverse hw)
    have hfl : (w.reverse.map List.reverse).flatten = w.flatten.reverse := by
      rw [List.reverse_flatten, List.map_reverse]
    rw [hfl, ← run_map_sign] at hq
    have h1 := tCircuit_lat' h (pauli_mem_lat q)
    rw [zero_add] at h1
    have h2 : wordUnitary w = (((w.flatten.reverse.map fun a => (a.1, -a.2)).map rot).prod)ᴴ := by
      rw [← conjTranspose_prod_rot, conjTranspose_conjTranspose, wordUnitary]
    rw [h2, conjTranspose_conjTranspose] at h1
    have h3 := list_exponent hq h1
    rwa [List.length_map, List.length_reverse] at h3

theorem main : Statement := by
  intro n w hw
  have hlay : ∀ L ∈ w, IsLayer L := by
    rcases hw with hw | hw
    · exact hw.1
    · exact fun L hL => hw.1 L (List.mem_reverse.2 hL)
  refine ⟨⟨tCircuit_word w hlay, fun m hm => le_of_tCircuit w hw hm⟩, fun hlen => ?_⟩
  refine ⟨tDepthCircuit_word w hlay, fun d hd => ?_⟩
  obtain ⟨m, hm, hU⟩ := tCircuit_of_depth hd
  have h1 := (le_of_tCircuit w hw hU).trans hm
  by_contra hlt
  have h2 : n * d ≤ n * (w.length - 1) := Nat.mul_le_mul_left n (by omega)
  omega

/-! ### Arbitrary words -/

theorem denominatorLE_iff {k : ℕ} {X : Matrix (Index n) (Index n) ℂ} :
    DenominatorLE k X ↔ X ∈ Lat n k := by
  have hC : ∀ x : ℤ√2, toC x = (x.re : ℂ) + (x.im : ℂ) * ((√2 : ℝ) : ℂ) := by
    intro x
    simp [toC, Zsqrtd.toReal]
  have hk : r2 ^ k ≠ 0 := pow_ne_zero k r2_ne
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨fun q => ⟨a q, b q⟩, ?_⟩
    have h1 : r2 ^ k • vec k (fun q => (⟨a q, b q⟩ : ℤ√2)) = r2 ^ k • X := by
      rw [show r2 ^ k • X = ((√2 : ℝ) : ℂ) ^ k • X from rfl, h, vec, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_smul, hC, ← mul_assoc, inv_pow, mul_inv_cancel₀ hk, one_mul]
    exact smul_right_injective _ hk h1
  · rintro ⟨c, rfl⟩
    refine ⟨fun q => (c q).re, fun q => (c q).im, ?_⟩
    rw [show ((√2 : ℝ) : ℂ) ^ k • vec k c = r2 ^ k • vec k c from rfl, vec, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_smul, hC, ← mul_assoc, inv_pow, mul_inv_cancel₀ hk, one_mul]

theorem res_eq_zero {x : ℤ√2} (h : res x = 0) : ∃ y, x = root * y := by
  have h1 : ((x.re : ℤ) : ZMod 2) = 0 := by
    have h2 : res x = (x.re : ZMod 2) := by simp [res, Zsqrtd.lift]
    rw [← h2, h]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.re 2).1 h1
  refine ⟨⟨x.im, k⟩, ?_⟩
  ext
  · simp only [root, Zsqrtd.re_mul]
    rw [hk]
    push_cast
    ring
  · simp [root, Zsqrtd.im_mul]

/-- The denominator exponent of the conjugation by a product of `N ≥ 1` rotations is smaller than
`N` exactly when the product of the residue maps over `F₂` is zero. -/
theorem exponent_lt_iff (l : List (Label n × ℤˣ)) (hl : l ≠ []) :
    (∀ q, ((l.map rot).prod)ᴴ * pauli q * (l.map rot).prod ∈ Lat n (l.length - 1)) ↔
      ∀ q, run l (Pi.single q 1) = 0 := by
  have hpos : 0 < l.length := List.length_pos_iff.2 hl
  constructor
  · intro h q
    by_contra hne
    have := list_exponent hne (h q)
    omega
  · intro h q
    obtain ⟨c', h', hr'⟩ := conj_list l 0 (Pi.single q 1)
    rw [vec_single, zero_add] at h'
    rw [res_single, h q] at hr'
    choose d hd using fun r => res_eq_zero (congrFun hr' r)
    refine ⟨d, ?_⟩
    rw [h', vec_succ, show l.length - 1 + 1 = l.length by omega]
    congr 1
    funext r
    exact (hd r).symm

theorem run_zero (l : List (Label n × ℤˣ)) : run l (0 : Label n → ZMod 2) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [run_cons, show step a.1 (0 : Label n → ZMod 2) = 0 from ?_, ih]
    funext q
    simp [step]

/-- A word containing the identity has zero residue. -/
theorem run_of_zero_mem {l : List (Label n × ℤˣ)} {a : Label n × ℤˣ} (ha : a ∈ l) (h0 : a.1 = 0) :
    ∀ v : Label n → ZMod 2, run l v = 0 := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons b l ih =>
    intro v
    rw [run_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [show step a.1 v = 0 from ?_, run_zero]
      funext q
      rw [step, h0, symp_comm, symp_zero_right, if_neg (by decide)]
      rfl
    · exact ih ha _

/-- A single nonidentity Pauli operator is a layer. -/
theorem isLayer_singleton {a : Label n × ℤˣ} (h : a.1 ≠ 0) : IsLayer [a] := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy
    rw [List.mem_singleton.1 hx, List.mem_singleton.1 hy]
    exact symp_self _
  · change LinearIndependent (ZMod 2) fun i : Fin 1 => ([a].get i).1
    rw [linearIndependent_unique_iff]
    exact h

theorem flatten_map_singleton {α : Type*} (l : List α) : (l.map fun a => [a]).flatten = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.flatten_cons, ih]; rfl

theorem main_criterion : StatementCriterion := by
  intro n l hl
  refine ⟨fun q => ?_, ?_, ?_⟩
  · rw [denominatorLE_iff]
    obtain ⟨c', h', -⟩ := conj_list l 0 (Pi.single q 1)
    rw [vec_single, zero_add] at h'
    exact ⟨c', h'.symm⟩
  · simp only [denominatorLE_iff]
    exact exponent_lt_iff l hl
  · rintro ⟨q, hq⟩
    refine ⟨?_, fun m hm => ?_⟩
    · have h0 : ∀ a ∈ l, a.1 ≠ 0 := by
        intro a ha h
        exact hq (run_of_zero_mem ha h _)
      have h1 := tCircuit_word (l.map fun a => [a]) (by
        intro L hL
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hL
        exact isLayer_singleton (h0 a ha))
      rwa [wordUnitary, flatten_map_singleton] at h1
    · refine list_exponent hq ?_
      have := tCircuit_lat hm (pauli_mem_lat q)
      rwa [zero_add] at this

end PauliLayers
