import SSMComposition.Statement

set_option autoImplicit false

/-!
# Readability checks

The stream positions agree with the source's `x_{1+(i-1)N+j} = f_i(j)`; the answer of the
composition task is the iterated composition; full precision implies precision; a decoder may be
replaced by a readout whose first coordinate is literally the answer; interval summaries compute the
states.
-/

namespace SSMComposition

open Matrix

theorem tableStream_one (N a : ℕ) (table : ℕ → ℕ → ℕ) : tableStream N a table 1 = a := by
  simp [tableStream]

theorem tableStream_entry (N a : ℕ) (table : ℕ → ℕ → ℕ) (i j : ℕ) (hj : j < N) :
    tableStream N a table (2 + i * N + j) = table i j := by
  have h : 2 + i * N + j - 2 = j + i * N := by omega
  have hN : 0 < N := by omega
  simp only [tableStream, h, Nat.add_mul_div_right _ _ hN, Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.zero_add]
  rw [if_neg (by omega)]

/-- The first token of a composition instance is `a`. -/
theorem composition_stream_one {N K : ℕ} (I : (composition N K).Instance) :
    (composition N K).stream I 1 = I.1 := by
  simp [composition, tableStream]

/-- The token at time `2 + i N + j` of a composition instance is `f_i(j)` (counted from `0`). -/
theorem composition_stream_entry {N K : ℕ} (I : (composition N K).Instance) (i : Fin K)
    (j : Fin N) : (composition N K).stream I (2 + i * N + j) = I.2 i j := by
  have h := tableStream_entry N I.1
    (fun i j => if hij : i < K ∧ j < N then I.2 ⟨i, hij.1⟩ ⟨j, hij.2⟩ else 0) i j j.2
  simp only [i.2, j.2, and_self, dite_true, Fin.eta] at h
  exact h

/-- One function: the answer is `f_0(a)`. -/
theorem answer_one {N : ℕ} (a : Fin N) (f : Fin 1 → Fin N → Fin N) :
    (composition N 1).answer (a, f) = f 0 a := by
  simp [composition, pointer]

/-- Two functions: the answer is `f_1(f_0(a))`. -/
theorem answer_two {N : ℕ} (a : Fin N) (f : Fin 2 → Fin N → Fin N) :
    (composition N 2).answer (a, f) = f 1 (f 0 a) := by
  simp [composition, pointer]

theorem HasFullPrecision.hasPrecision {L d m : ℕ} {S : SSM L d m} {T : Task} {p : ℕ}
    (hS : HasFullPrecision S T p) : HasPrecision S T p := by
  obtain ⟨V, hV, h⟩ := hS
  exact ⟨V, hV, fun I => (h I).1⟩

theorem HasPrecision.mono {L d m : ℕ} {S : SSM L d m} {T : Task} {p q : ℕ}
    (hS : HasPrecision S T p) (hpq : p ≤ q) : HasPrecision S T q := by
  obtain ⟨V, hV, h⟩ := hS
  exact ⟨V, hV.trans (Nat.pow_le_pow_right (by omega) hpq), h⟩

/-- The state after an interval is the interval summary applied to the state before it. -/
theorem scan_add {L d m : ℕ} (S : SSM L d m) (x : ℕ → ℕ) (ℓ s k : ℕ) :
    S.h x ℓ (s + k) = (S.segment x ℓ s k).1 *ᵥ S.h x ℓ s + (S.segment x ℓ s k).2 := by
  induction k with
  | zero => simp [SSM.segment]
  | succ k ih =>
    have : S.h x ℓ (s + (k + 1)) =
        S.A ℓ (s + k + 1) (S.y x (ℓ - 1) (s + k + 1)) *ᵥ S.h x ℓ (s + k) +
          S.B ℓ (s + k + 1) (S.y x (ℓ - 1) (s + k + 1)) *ᵥ S.y x (ℓ - 1) (s + k + 1) := rfl
    rw [this, ih]
    simp only [SSM.segment, mulVec_add, mulVec_mulVec, add_assoc]

/-- The SSM `S` with the readout of layer `L` followed by a map `D`. -/
def SSM.postcompose {L d m : ℕ} (S : SSM L d m) (D : (Fin m → ℝ) → Fin m → ℝ) : SSM L d m :=
  { S with out := fun ℓ t h u => if ℓ = L then D (S.out ℓ t h u) else S.out ℓ t h u }

theorem SSM.postcompose_y {L d m : ℕ} (S : SSM L d m) (D : (Fin m → ℝ) → Fin m → ℝ)
    (x : ℕ → ℕ) {ℓ : ℕ} (hℓ : ℓ < L) (t : ℕ) : (S.postcompose D).y x ℓ t = S.y x ℓ t := by
  induction ℓ generalizing t with
  | zero => rfl
  | succ ℓ ih =>
    have hu : (S.postcompose D).y x ℓ = S.y x ℓ := funext fun t => ih (by omega) t
    have hs : ∀ t, (S.postcompose D).scan (ℓ + 1) (S.y x ℓ) t = S.scan (ℓ + 1) (S.y x ℓ) t := by
      intro t
      induction t with
      | zero => rfl
      | succ t it => simp only [SSM.scan, it]; rfl
    simp only [SSM.y, hu, hs]
    simp only [SSM.postcompose]
    rw [if_neg (by omega)]

/-- An arbitrary decoder gives nothing beyond the readout `out_{L,n}`: an SSM that solves a task
becomes, after a change of the last readout alone, an SSM all of whose output coordinates are
literally the answer. -/
theorem Solves.literal {L d m : ℕ} {S : SSM L d m} {T : Task} (hL : 1 ≤ L) (hS : Solves S T) :
    ∃ D : (Fin m → ℝ) → Fin m → ℝ, ∀ I i,
      (S.postcompose D).y (T.stream I) L T.length i = T.answer I := by
  obtain ⟨dec, hdec⟩ := hS
  refine ⟨fun v _ => dec v, fun I i => ?_⟩
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ, L = ℓ + 1 := ⟨L - 1, by omega⟩
  have hu : (S.postcompose fun v _ => (dec v : ℝ)).y (T.stream I) ℓ = S.y (T.stream I) ℓ :=
    funext fun t => S.postcompose_y _ _ (by omega) t
  have hs : ∀ t, (S.postcompose fun v _ => (dec v : ℝ)).scan (ℓ + 1) (S.y (T.stream I) ℓ) t =
      S.scan (ℓ + 1) (S.y (T.stream I) ℓ) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t it => simp only [SSM.scan, it]; rfl
  rw [← hdec I]
  simp only [SSM.y, hu, hs]
  simp [SSM.postcompose]

end SSMComposition
