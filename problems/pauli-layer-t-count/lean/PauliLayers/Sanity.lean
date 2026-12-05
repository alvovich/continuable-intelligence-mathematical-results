import PauliLayers.Main

/-! # Meaning of the definitions, examples and degenerate cases -/

set_option autoImplicit false

namespace PauliLayers

open Matrix Complex

variable {n : ℕ}

theorem layerSpan_singleton (a : Label n × ℤˣ) {q : Label n} (hq : q ∈ layerSpan [a])
    (h0 : q ≠ 0) : q = a.1 := by
  have : {p : Label n | ∃ b ∈ [a], b.1 = p} = {a.1} := by
    ext p
    simp [eq_comm]
  rw [layerSpan, this, Submodule.mem_span_singleton] at hq
  obtain ⟨c, rfl⟩ := hq
  rcases zmod_two c with rfl | rfl
  · exact absurd (zero_smul _ _) h0
  · exact one_smul _ _

/-- Two layers of one operator each are linked exactly when the operators anticommute. -/
theorem linked_singleton {a b : Label n × ℤˣ} (hb : b.1 ≠ 0) :
    Linked [a] [b] ↔ symp a.1 b.1 = 1 := by
  constructor
  · intro h
    obtain ⟨c, hc, hcb⟩ := h b.1 (mem_layerSpan List.mem_cons_self) hb
    rwa [List.mem_singleton.1 hc] at hcb
  · intro h q hq hq0
    exact ⟨a, List.mem_cons_self, by rw [layerSpan_singleton b hq hq0, h]⟩

/-- A list of nonidentity Pauli operators with anticommuting neighbours is a layered word. -/
theorem isLayered_chain (l : List (Label n × ℤˣ)) (h0 : ∀ a ∈ l, a.1 ≠ 0)
    (h : l.IsChain fun a b => symp a.1 b.1 = 1) : IsLayered (l.map fun a => [a]) := by
  refine ⟨?_, ?_⟩
  · intro L hL
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hL
    exact isLayer_singleton (h0 a ha)
  · rw [List.isChain_map]
    induction l with
    | nil => exact List.IsChain.nil
    | cons a l ih =>
      cases l with
      | nil => exact List.IsChain.singleton _
      | cons b l =>
        rw [List.isChain_cons_cons] at h ⊢
        exact ⟨(linked_singleton (h0 b (by simp))).2 h.1,
          ih (fun c hc => h0 c (List.mem_cons_of_mem _ hc)) h.2⟩

/-- **Anticommuting neighbours.** The T-count of a product of rotations about nonidentity Pauli
operators, each of which anticommutes with the next one, is the number of rotations. -/
theorem tCount_chain (l : List (Label n × ℤˣ)) (h0 : ∀ a ∈ l, a.1 ≠ 0)
    (h : l.IsChain fun a b => symp a.1 b.1 = 1) :
    IsLeast {m | TCircuit m ((l.map rot).prod)} l.length := by
  have := (main n (l.map fun a => [a]) (Or.inl (isLayered_chain l h0 h))).1
  rwa [wordUnitary, flatten_map_singleton] at this

/-- **Periodic words.** -/
theorem tCount_periodic (l : List (Label n × ℤˣ)) (h0 : ∀ a ∈ l, a.1 ≠ 0)
    (h : (l ++ l).IsChain fun a b => symp a.1 b.1 = 1) (r : ℕ) :
    IsLeast {m | TCircuit m ((l.map rot).prod ^ r)} (r * l.length) := by
  have hch : ((List.replicate r l).flatten).IsChain fun a b => symp a.1 b.1 = 1 := by
    rw [List.isChain_append] at h
    induction r with
    | zero => exact List.IsChain.nil
    | succ r ih =>
      rw [List.replicate_succ, List.flatten_cons, List.isChain_append]
      refine ⟨h.1, ih, ?_⟩
      intro x hx y hy
      refine h.2.2 x hx y ?_
      cases r with
      | zero => simp at hy
      | succ r =>
        rw [List.replicate_succ, List.flatten_cons] at hy
        cases l with
        | nil => simp at hx
        | cons a l => simpa using hy
  have h1 := tCount_chain _ (fun a ha => by
    obtain ⟨M, hM, haM⟩ := List.mem_flatten.1 ha
    rw [List.eq_of_mem_replicate hM] at haM
    exact h0 a haM) hch
  have h2 : ((List.replicate r l).flatten.map rot).prod = (l.map rot).prod ^ r := by
    clear hch h1
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.replicate_succ, List.flatten_cons, List.map_append, List.prod_append, pow_succ', ih]
  have h3 : (List.replicate r l).flatten.length = r * l.length := by simp
  rwa [h2, h3] at h1

theorem isLayer_of_injective (z : Fin n → Label n) (hc : ∀ i j, symp (z i) (z j) = 0)
    (hi : LinearIndependent (ZMod 2) z) :
    IsLayer ((List.finRange n).map fun j => (z j, (1 : ℤˣ))) := by
  refine ⟨?_, ?_⟩
  · intro a ha b hb
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
    exact hc i j
  · let f : Fin ((List.finRange n).map fun j => (z j, (1 : ℤˣ))).length → Fin n :=
      fun i => i.cast (by simp)
    have hf : Function.Injective f := fun i j h => Fin.cast_injective _ h
    convert hi.comp f hf using 1
    funext i
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange, Function.comp, f]
    rfl

theorem linearIndependent_single (x : ZMod 2 × ZMod 2) (hx : x ≠ 0) :
    LinearIndependent (ZMod 2) fun j : Fin n => (Pi.single j x : Label n) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrFun hg i
  rw [Finset.sum_apply, Finset.sum_eq_single i] at h
  · rw [Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply] at h
    exact (smul_eq_zero.1 h).resolve_right hx
  · intro b _ hb
    rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hb), smul_zero]
  · simp

/-- The hypotheses of the main theorem are satisfiable with full layers: all operators `X` on `n`
qubits, then all operators `Z`. -/
theorem isLayered_xz : IsLayered
    [(List.finRange n).map fun j => (xl j, (1 : ℤˣ)),
      (List.finRange n).map fun j => (zl j, (1 : ℤˣ))] := by
  have hzz : ∀ i j : Fin n, symp (zl i) (zl j) = 0 := by
    intro i j
    rw [symp_zl]
    by_cases h : i = j
    · subst h; simp [zl]
    · simp [zl, Pi.single_eq_of_ne h]
  have hxx : ∀ i j : Fin n, symp (xl i) (xl j) = 0 := by
    intro i j
    rw [symp_xl]
    by_cases h : i = j
    · subst h; simp [xl]
    · simp [xl, Pi.single_eq_of_ne h]
  refine ⟨?_, ?_⟩
  · intro L hL
    rcases List.mem_cons.1 hL with rfl | hL
    · exact isLayer_of_injective xl hxx (linearIndependent_single (1, 0) (by decide))
    · rw [List.mem_singleton.1 hL]
      exact isLayer_of_injective zl hzz (linearIndependent_single (0, 1) (by decide))
  · rw [List.isChain_cons_cons]
    refine ⟨?_, List.IsChain.singleton _⟩
    intro q hq hq0
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hq0
    have h1 : (q j).1 = 0 := by
      rw [← symp_zl]
      refine symp_layerSpan ?_ hq
      intro a ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      exact hzz j i
    refine ⟨(xl j, 1), List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
    change symp (xl j) q = 1
    rw [symp_xl]
    rcases zmod_two (q j).2 with h2 | h2
    · exact absurd (Prod.ext h1 h2) hj
    · exact h2

/-- The hypotheses of the main theorem hold together: two full layers on one qubit. -/
theorem statement_witness : ∃ (n : ℕ) (w : Word n)
    (_ : IsLayered w ∨ IsLayered (w.reverse)) (_ : n * (w.length - 1) < w.flatten.length), True :=
  ⟨1, _, Or.inl isLayered_xz, by simp, trivial⟩

/-- Two full layers on `n ≥ 1` qubits: T-count `2 n`, T-depth `2`. -/
theorem two_full_layers (n : ℕ) (hn : 0 < n) :
    IsLeast {m | TCircuit m (wordUnitary
      [(List.finRange n).map fun j => (xl j, (1 : ℤˣ)),
        (List.finRange n).map fun j => (zl j, (1 : ℤˣ))])} (2 * n) ∧
    IsLeast {d | TDepthCircuit d (wordUnitary
      [(List.finRange n).map fun j => (xl j, (1 : ℤˣ)),
        (List.finRange n).map fun j => (zl j, (1 : ℤˣ))])} 2 := by
  have h := main n _ (Or.inl isLayered_xz)
  have hlen : ([(List.finRange n).map fun j => (xl j, (1 : ℤˣ)),
        (List.finRange n).map fun j => (zl j, (1 : ℤˣ))] : Word n).flatten.length = 2 * n := by
    simp [two_mul]
  rw [hlen] at h
  exact ⟨h.1, h.2 (by simp; omega)⟩

/-- A word of `n ≥ 1` qubits all of whose layers are full satisfies the hypothesis of the T-depth
clause. -/
theorem full_layers (hn : 0 < n) (w : Word n) (hw : w ≠ []) (h : ∀ L ∈ w, L.length = n) :
    n * (w.length - 1) < w.flatten.length := by
  have h2 : w.flatten.length = n * w.length := by
    rw [List.length_flatten, List.map_congr_left (g := fun _ => n) fun L hL => h L hL]
    simp [mul_comm]
  have h3 : 0 < w.length := List.length_pos_iff.2 hw
  rw [h2]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hn

/-- Witness of the criterion: one rotation about `X` on one qubit. -/
theorem criterion_witness : ∃ (n : ℕ) (l : List (Label n × ℤˣ)) (_ : l ≠ []),
    (∃ _ : Label n, True) ∧ ∃ (_ : ∃ q, run l (Pi.single q 1) ≠ 0), True := by
  let x : Label 1 := xl (0 : Fin 1)
  let z : Label 1 := zl (0 : Fin 1)
  have h1 : symp x z = 1 := by
    rw [symp_xl]
    simp [z, zl]
  have h2 : z + x ≠ z := by
    intro h
    have := congrArg (fun q : Label 1 => (q (0 : Fin 1)).1) h
    simp [z, x, zl, xl] at this
  refine ⟨1, [(x, 1)], List.cons_ne_nil _ _, ⟨z, trivial⟩, ⟨z, ?_⟩, trivial⟩
  refine Function.ne_iff.2 ⟨z, ?_⟩
  change step x (Pi.single z 1) z ≠ 0
  rw [step, if_pos h1, Pi.single_eq_same, Pi.single_eq_of_ne h2, add_zero]
  exact one_ne_zero

/-- The empty word is layered, and its product, the identity, has T-count `0`. -/
theorem tCount_nil : IsLeast {m | TCircuit m (1 : Matrix (Index n) (Index n) ℂ)} 0 :=
  ⟨TCircuit.clifford isClifford_one, fun _ _ => Nat.zero_le _⟩

/-- Without the hypothesis the statement fails: two equal neighbours with opposite signs. -/
theorem rot_mul_rot_neg (p : Label n) : rot (p, 1) * rot (p, -1) = 1 := by
  have hcs : (Real.cos (Real.pi / 8) : ℂ) ^ 2 + (Real.sin (Real.pi / 8) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi / 8)
  have h := conj_aux (pauli p) 1 (Real.cos (Real.pi / 8) : ℂ)
    (-((Real.sin (Real.pi / 8) : ℂ) * I))
  have h1 : rot (p, 1) = (Real.cos (Real.pi / 8) : ℂ) • (1 : Matrix (Index n) (Index n) ℂ) +
      (-((Real.sin (Real.pi / 8) : ℂ) * I)) • pauli p := by
    rw [rot_eq, neg_smul, sub_eq_add_neg]
    simp
  have h2 : rot (p, -1) = (Real.cos (Real.pi / 8) : ℂ) • (1 : Matrix (Index n) (Index n) ℂ) -
      (-((Real.sin (Real.pi / 8) : ℂ) * I)) • pauli p := by
    rw [rot_eq]
    simp
  rw [mul_one, mul_one, one_mul, sub_self, smul_zero, add_zero, pauli_mul_self,
    ← h1, ← h2] at h
  rw [h, ← sub_smul, show (Real.cos (Real.pi / 8) : ℂ) ^ 2 -
    (-((Real.sin (Real.pi / 8) : ℂ) * I)) ^ 2 = 1 by
      linear_combination hcs - (Real.sin (Real.pi / 8) : ℂ) ^ 2 * I_sq, one_smul]

end PauliLayers
