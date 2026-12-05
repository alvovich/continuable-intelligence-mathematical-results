import BCMPK5.Games

/-!
# Block codes of directions

A code of the finite set of directions `D` by binary words of a fixed length `b ≥ 1`
(Section 5.3, p. 28: "it suffices to introduce `⌈log |C|⌉ − 1` intermediate levels between each
two nodes of the tree"), and its two uses.

* Branches: the decoding `decB` of binary branches block by block, its continuity, and
  `decB ∘ encB = id`.
* Nodes: the encoding `encL` of a node `u ∈ D^*` as the binary node of length `b · |u|`, and the
  decoding of a binary node `w = encL u ++ P` with `|P| < b` into its full blocks `decU w = u` and
  its partial block `partOf w = P`.
-/

set_option autoImplicit false

namespace BCMPK5

open BCMP

/-- A block length `b ≥ 1` with an injective code `D ↪ (Fin b → Bool)`:
`b = max 1 ⌈log₂ |D|⌉`. -/
theorem exists_code (D : Type) [Finite D] : ∃ b, 0 < b ∧ Nonempty (D ↪ (Fin b → Bool)) := by
  have := Fintype.ofFinite D
  refine ⟨max 1 (Nat.clog 2 (Fintype.card D)), Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _),
    Function.Embedding.nonempty_of_card_le ?_⟩
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  calc Fintype.card D ≤ 2 ^ Nat.clog 2 (Fintype.card D) := Nat.le_pow_clog (by norm_num) _
    _ ≤ 2 ^ max 1 (Nat.clog 2 (Fintype.card D)) :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)

section Branches

variable {D : Type} {b : ℕ}

/-- Decoding of one block: the direction whose code is `w`, and `d0` if `w` is no code. -/
noncomputable def decodeBlock (c : D → (Fin b → Bool)) (d0 : D) (w : Fin b → Bool) : D := by
  classical
  exact if h : ∃ d, c d = w then h.choose else d0

theorem decodeBlock_code (c : D → (Fin b → Bool)) (hc : Function.Injective c) (d0 d : D) :
    decodeBlock c d0 (c d) = d := by
  have h : ∃ d', c d' = c d := ⟨d, rfl⟩
  unfold decodeBlock
  rw [dif_pos h]
  exact hc h.choose_spec

/-- Decoding of a binary branch block by block: block `n` is the letters `b n, …, b n + b - 1`. -/
noncomputable def decB (c : D → (Fin b → Bool)) (d0 : D) : Branch Bool → Branch D :=
  fun x n => decodeBlock c d0 (fun j : Fin b => x (b * n + j))

/-- Encoding of a branch of `D^ω` block by block. -/
def encB (c : D → (Fin b → Bool)) (hb : 0 < b) (y : Branch D) : Branch Bool :=
  fun t => c (y (t / b)) ⟨t % b, Nat.mod_lt _ hb⟩

/-- Each letter of `decB x` depends on `b` letters of `x`, so `decB` is continuous for the
product topologies of the discrete alphabets. -/
theorem continuous_decB (c : D → (Fin b → Bool)) (d0 : D) :
    @Continuous (Branch Bool) (Branch D) (branchTopology Bool) (branchTopology D) (decB c d0) := by
  let _ : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  change Continuous (decB c d0)
  refine continuous_pi fun n => ?_
  have h1 : Continuous (fun x : ℕ → Bool => fun j : Fin b => x (b * n + j)) :=
    continuous_pi fun j => continuous_apply _
  exact (continuous_of_discreteTopology (f := decodeBlock c d0)).comp h1

/-- Block arithmetic: `(b n + r) / b = n` and `(b n + r) % b = r` for `r < b`. -/
theorem block_div {n r : ℕ} (hr : r < b) : (b * n + r) / b = n := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.lt_of_le_of_lt (Nat.zero_le r) hr),
    Nat.div_eq_of_lt hr, zero_add]

theorem block_mod {n r : ℕ} (hr : r < b) : (b * n + r) % b = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

theorem decB_encB (c : D → (Fin b → Bool)) (hc : Function.Injective c) (hb : 0 < b) (d0 : D)
    (y : Branch D) : decB c d0 (encB c hb y) = y := by
  funext n
  have hblock : (fun j : Fin b => encB c hb y (b * n + j)) = c (y n) := by
    funext j
    simp only [encB]
    rw [block_div j.isLt]
    congr 1
    exact Fin.ext (block_mod j.isLt)
  simp only [decB]
  rw [hblock, decodeBlock_code c hc]

end Branches

/-- A block code of the directions `D`: an injective code by words of length `b ≥ 1`, and a
default direction `d0` for the decoding of words that are no code. -/
structure BlockCode (D : Type) (b : ℕ) where
  /-- The code of a direction. -/
  c : D → Fin b → Bool
  /-- The code is injective. -/
  inj : Function.Injective c
  /-- The value of the decoding on a word that is no code. -/
  d0 : D
  /-- The block length is positive. -/
  pos : 0 < b

namespace BlockCode

variable {D : Type} {b : ℕ} (K : BlockCode D b)

/-- The code of a direction as a list of `b` bits. -/
def codeL (d : D) : List Bool := List.ofFn (K.c d)

theorem length_codeL (d : D) : (K.codeL d).length = b := List.length_ofFn

theorem getD_codeL (d : D) (r : Fin b) : (K.codeL d).getD r false = K.c d r := by
  rw [List.getD_eq_getElem _ _ (by rw [length_codeL]; exact r.isLt)]
  simp [codeL]

theorem codeL_inj {d d' : D} (h : K.codeL d = K.codeL d') : d = d' :=
  K.inj (List.ofFn_injective h)

/-- The first `r + 1` bits of a code are the first `r` bits followed by bit `r`. -/
theorem take_succ_codeL (d : D) (r : Fin b) :
    (K.codeL d).take r ++ [K.c d r] = (K.codeL d).take (r + 1) := by
  rw [List.take_succ_eq_append_getElem (by rw [length_codeL]; exact r.isLt)]
  simp [codeL]

theorem length_take_codeL (d : D) {r : ℕ} (hr : r ≤ b) : ((K.codeL d).take r).length = r := by
  rw [List.length_take, length_codeL, Nat.min_eq_left hr]

/-- The binary node encoding a node of `D^*`: the codes of its letters, block after block. -/
def encL (u : List D) : List Bool := u.flatMap K.codeL

theorem encL_cons (a : D) (u : List D) : K.encL (a :: u) = K.codeL a ++ K.encL u := by
  simp [encL]

theorem encL_append_single (u : List D) (d : D) : K.encL (u ++ [d]) = K.encL u ++ K.codeL d := by
  simp [encL, List.flatMap_append]

theorem length_encL (u : List D) : (K.encL u).length = b * u.length := by
  induction u with
  | nil => simp [encL]
  | cons a u ih =>
    rw [encL_cons, List.length_append, ih, length_codeL, List.length_cons]
    ring

/-- Letter `t` of `encL u` is bit `t % b` of the code of letter `t / b` of `u`. -/
theorem getD_encL (u : List D) (t : ℕ) (ht : t < b * u.length) (x : Bool) :
    (K.encL u).getD t x = K.c (u.getD (t / b) K.d0) ⟨t % b, Nat.mod_lt _ K.pos⟩ := by
  induction u generalizing t with
  | nil => simp at ht
  | cons a u ih =>
    rw [encL_cons]
    by_cases htb : t < b
    · rw [List.getD_append _ _ _ _ (by rw [length_codeL]; exact htb),
        List.getD_eq_getElem _ _ (by rw [length_codeL]; exact htb)]
      have h1 : t / b = 0 := Nat.div_eq_of_lt htb
      simp only [h1, List.getD_cons_zero]
      simp only [codeL, List.getElem_ofFn]
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt htb).symm
    · push Not at htb
      rw [List.getD_append_right _ _ _ _ (by rw [length_codeL]; exact htb), length_codeL]
      have ht' : t - b < b * u.length := by
        rw [List.length_cons, Nat.mul_succ] at ht
        omega
      rw [ih (t - b) ht', Nat.div_eq_sub_div K.pos htb, List.getD_cons_succ]
      congr 1
      exact Fin.ext (Nat.mod_eq_sub_mod htb).symm

/-- The full blocks of a binary node, decoded. -/
noncomputable def decU (w : List Bool) : List D :=
  (List.range (w.length / b)).map fun i =>
    decodeBlock K.c K.d0 (fun j : Fin b => w.getD (b * i + j) false)

/-- The partial block of a binary node: the letters after its decoded full blocks. -/
noncomputable def partOf (w : List Bool) : List Bool := w.drop (b * (K.decU w).length)

theorem length_div (u : List D) (P : List Bool) (hP : P.length < b) :
    (K.encL u ++ P).length / b = u.length := by
  rw [List.length_append, length_encL, Nat.add_comm, Nat.add_mul_div_left _ _ K.pos,
    Nat.div_eq_of_lt hP, zero_add]

theorem decU_encL_append (u : List D) (P : List Bool) (hP : P.length < b) :
    K.decU (K.encL u ++ P) = u := by
  apply List.ext_getElem
  · simp only [decU, List.length_map, List.length_range]
    exact K.length_div u P hP
  · intro i h1 h2
    simp only [decU, List.getElem_map, List.getElem_range]
    have hblock : (fun j : Fin b => (K.encL u ++ P).getD (b * i + j) false) = K.c u[i] := by
      funext j
      have hlt : b * i + j < b * u.length := by
        have := Nat.mul_le_mul_left b (Nat.succ_le_of_lt h2)
        rw [Nat.mul_succ] at this
        omega
      rw [List.getD_append _ _ _ _ (by rw [length_encL]; exact hlt), K.getD_encL u _ hlt,
        block_div j.isLt, List.getD_eq_getElem _ _ h2]
      congr 1
      exact Fin.ext (block_mod j.isLt)
    rw [hblock, decodeBlock_code K.c K.inj]

theorem decU_encL (u : List D) : K.decU (K.encL u) = u := by
  simpa using K.decU_encL_append u [] K.pos

theorem partOf_encL_append (u : List D) (P : List Bool) (hP : P.length < b) :
    K.partOf (K.encL u ++ P) = P := by
  rw [partOf, K.decU_encL_append u P hP]
  exact List.drop_left' (K.length_encL u)

end BlockCode

end BCMPK5
