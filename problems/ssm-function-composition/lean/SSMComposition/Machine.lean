import SSMComposition.Sanity

set_option autoImplicit false

/-!
# Machines with a finite layer alphabet

A machine is an SSM whose layer outputs lie in a finite type `Y` and whose registers are indexed by
a finite type `R`; transitions are linear maps and input vectors are given directly. A machine
becomes an SSM by the indicator encoding of `Y`, with the next input vector appended to it.
-/

namespace SSMComposition

open Matrix

/-- A multi-layer machine with registers `R` and layer alphabet `Y`, started at the zero state. -/
structure Machine (R Y : Type) where
  /-- The embedding of a token at a time. -/
  emb : ℕ → ℕ → Y
  /-- The transition of a layer at a time. -/
  A : ℕ → ℕ → Y → (R → ℝ) →ₗ[ℝ] (R → ℝ)
  /-- The input vector of a layer at a time. -/
  b : ℕ → ℕ → Y → R → ℝ
  /-- The readout. -/
  out : ℕ → ℕ → (R → ℝ) → Y → Y

namespace Machine

variable {R Y : Type} (M : Machine R Y)

/-- The states of layer `ℓ` on the layer inputs `u`. -/
def scan (ℓ : ℕ) (u : ℕ → Y) : ℕ → R → ℝ
  | 0 => 0
  | t + 1 => M.A ℓ (t + 1) (u (t + 1)) (scan ℓ u t) + M.b ℓ (t + 1) (u (t + 1))

/-- The layer outputs. -/
def y (x : ℕ → ℕ) : ℕ → ℕ → Y
  | 0, t => M.emb (x t) t
  | ℓ + 1, t => M.out (ℓ + 1) t (M.scan (ℓ + 1) (y x ℓ) t) (y x ℓ t)

/-- The linear part of the interval summary applied to a vector. -/
def lin (x : ℕ → ℕ) (ℓ s : ℕ) (v : R → ℝ) : ℕ → R → ℝ
  | 0 => v
  | k + 1 => M.A ℓ (s + k + 1) (M.y x (ℓ - 1) (s + k + 1)) (lin x ℓ s v k)

/-- The translation part of the interval summary. -/
def aff (x : ℕ → ℕ) (ℓ s : ℕ) : ℕ → R → ℝ
  | 0 => 0
  | k + 1 => M.A ℓ (s + k + 1) (M.y x (ℓ - 1) (s + k + 1)) (aff x ℓ s k) +
      M.b ℓ (s + k + 1) (M.y x (ℓ - 1) (s + k + 1))

theorem scan_eq_aff (x : ℕ → ℕ) (ℓ t : ℕ) : M.scan ℓ (M.y x (ℓ - 1)) t = M.aff x ℓ 0 t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [scan, aff, ih, Nat.zero_add]

section Lift

open Classical in
/-- The encoding of a layer output after layer `ℓ` at time `t`: the indicator of the letter and the
input vector of the next layer. -/
noncomputable def code (L : ℕ) {m : ℕ} (q : Y ⊕ R ≃ Fin m) (ℓ t : ℕ) (w : Y) (i : Fin m) : ℝ :=
  Sum.elim (fun w' => if w' = w then 1 else 0)
    (fun r => if ℓ + 1 ≤ L then M.b (ℓ + 1) t w r else 0) (q.symm i)

open Classical in
/-- The letter of an encoding. -/
noncomputable def decode {m : ℕ} (w₀ : Y) (q : Y ⊕ R ≃ Fin m) (v : Fin m → ℝ) : Y :=
  if h : ∃ w, v (q (Sum.inl w)) = 1 then h.choose else w₀

theorem decode_code (L : ℕ) {m : ℕ} (w₀ : Y) (q : Y ⊕ R ≃ Fin m) (ℓ t : ℕ) (w : Y) :
    decode w₀ q (M.code L q ℓ t w) = w := by
  have h : ∃ w', M.code L q ℓ t w (q (Sum.inl w')) = 1 := ⟨w, by simp [code]⟩
  have key : ∀ w', M.code L q ℓ t w (q (Sum.inl w')) = 1 → w' = w := by
    intro w' hw'
    by_contra hne
    simp [code, hne] at hw'
  rw [decode, dif_pos h]
  exact key _ h.choose_spec

open Classical in
/-- The SSM of a machine. -/
noncomputable def toSSM (L : ℕ) {d m : ℕ} (w₀ : Y) (e : R ≃ Fin d) (q : Y ⊕ R ≃ Fin m) :
    SSM L d m where
  emb a t := M.code L q 0 t (M.emb a t)
  init _ _ := 0
  A ℓ t v := Matrix.of fun i j => M.A ℓ t (decode w₀ q v) (Pi.single (e.symm j) 1) (e.symm i)
  B _ _ _ := Matrix.of fun i j => if j = q (Sum.inr (e.symm i)) then 1 else 0
  out ℓ t h v := M.code L q ℓ t (M.out ℓ t (fun r => h (e r)) (decode w₀ q v))

variable (L : ℕ) {d m : ℕ} (w₀ : Y) (e : R ≃ Fin d) (q : Y ⊕ R ≃ Fin m)

theorem toSSM_A_mulVec (ℓ t : ℕ) (w : Y) (ℓ' t' : ℕ) (h : R → ℝ) :
    (M.toSSM L w₀ e q).A ℓ t (M.code L q ℓ' t' w) *ᵥ (fun i => h (e.symm i)) =
      fun i => M.A ℓ t w h (e.symm i) := by
  classical
  have : Fintype R := Fintype.ofEquiv _ e.symm
  funext i
  have h1 := (M.A ℓ t w).pi_apply_eq_sum_univ h
  rw [h1]
  simp only [toSSM, decode_code, mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [e.symm_apply_apply, mul_comm]
  congr 1
  have h2 : (Pi.single r 1 : R → ℝ) = fun j => if r = j then 1 else 0 := by
    funext r'
    simp [Pi.single_apply, eq_comm]
  rw [← h2]

theorem toSSM_B_mulVec {ℓ : ℕ} (hℓ : ℓ + 1 ≤ L) (ℓ' t' t : ℕ) (v : Fin m → ℝ) (w : Y) :
    (M.toSSM L w₀ e q).B ℓ' t' v *ᵥ M.code L q ℓ t w = fun i => M.b (ℓ + 1) t w (e.symm i) := by
  funext i
  simp [toSSM, mulVec, dotProduct, code, hℓ]

theorem toSSM_scan {ℓ : ℕ} (hℓ : ℓ + 1 ≤ L) (u : ℕ → Y) (t : ℕ) :
    (M.toSSM L w₀ e q).scan (ℓ + 1) (fun t => M.code L q ℓ t (u t)) t =
      fun i => M.scan (ℓ + 1) u t (e.symm i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [SSM.scan, ih, toSSM_A_mulVec, M.toSSM_B_mulVec L w₀ e q hℓ, scan]
    rfl

theorem toSSM_y (x : ℕ → ℕ) : ∀ ℓ ≤ L, ∀ t,
    (M.toSSM L w₀ e q).y x ℓ t = M.code L q ℓ t (M.y x ℓ t)
  | 0, _, _ => rfl
  | ℓ + 1, hℓ, t => by
    have h := funext (toSSM_y x ℓ (by omega))
    simp only [SSM.y, h, M.toSSM_scan L w₀ e q hℓ, y]
    simp only [toSSM, decode_code, e.symm_apply_apply]

theorem toSSM_h (x : ℕ → ℕ) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ L) (t : ℕ) :
    (M.toSSM L w₀ e q).h x ℓ t = fun i => M.aff x ℓ 0 t (e.symm i) := by
  obtain ⟨ℓ, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  have h := funext (M.toSSM_y L w₀ e q x ℓ (by omega))
  rw [SSM.h, Nat.add_sub_cancel, h, M.toSSM_scan L w₀ e q hℓ, ← M.scan_eq_aff, Nat.add_sub_cancel]

theorem toSSM_segment (x : ℕ → ℕ) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ L) (s k : ℕ) :
    (∀ i r, ((M.toSSM L w₀ e q).segment x ℓ s k).1 i (e r) =
      M.lin x ℓ s (open Classical in Pi.single r 1) k (e.symm i)) ∧
    ((M.toSSM L w₀ e q).segment x ℓ s k).2 = fun i => M.aff x ℓ s k (e.symm i) := by
  classical
  obtain ⟨ℓ, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  induction k with
  | zero =>
    refine ⟨fun i r => ?_, rfl⟩
    simp only [SSM.segment, lin, Matrix.one_apply, Pi.single_apply, Equiv.symm_apply_eq]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    simp only [SSM.segment, Nat.add_sub_cancel, M.toSSM_y L w₀ e q x ℓ (by omega), lin, aff]
    refine ⟨fun i r => ?_, ?_⟩
    · have hcol : (fun i => ((M.toSSM L w₀ e q).segment x (ℓ + 1) s k).1 i (e r)) =
          fun i => M.lin x (ℓ + 1) s (Pi.single r 1) k (e.symm i) := funext fun i => ih1 i r
      have h2 := congrFun (M.toSSM_A_mulVec L w₀ e q (ℓ + 1) (s + k + 1)
        (M.y x ℓ (s + k + 1)) ℓ (s + k + 1) (M.lin x (ℓ + 1) s (Pi.single r 1) k)) i
      rw [← hcol] at h2
      rw [Matrix.mul_apply']
      exact h2
    · rw [ih2, toSSM_A_mulVec, M.toSSM_B_mulVec L w₀ e q hℓ]
      rfl

include w₀ e in
/-- A machine all of whose interval summaries have entries in a set `V` of at most `2 ^ p` reals
containing `0` and `1`, and which solves a task, gives an SSM with full precision `p`. -/
theorem exists_ssm [Finite Y] [DecidableEq R] (T : Task) (p : ℕ) (V : Finset ℝ)
    (hV : V.card ≤ 2 ^ p) (h0 : 0 ∈ V) (h1 : 1 ∈ V)
    (hsolve : ∃ D : Y → ℕ, ∀ I, D (M.y (T.stream I) L T.length) = T.answer I)
    (hlin : ∀ I ℓ s k r r', 1 ≤ ℓ → ℓ ≤ L → s + k ≤ T.length →
      M.lin (T.stream I) ℓ s (Pi.single r 1) k r' ∈ V)
    (haff : ∀ I ℓ s k r, 1 ≤ ℓ → ℓ ≤ L → s + k ≤ T.length → M.aff (T.stream I) ℓ s k r ∈ V) :
    ∃ (m : ℕ) (S : SSM L d m), Solves S T ∧ HasFullPrecision S T p ∧
      ((∀ ℓ t w r r', r ≠ r' → M.A ℓ t w (Pi.single r 1) r' = 0) →
        S.IsDiagonal) := by
  classical
  have : Finite R := Finite.of_equiv _ e.symm
  obtain ⟨m, ⟨q⟩⟩ := Finite.exists_equiv_fin (Y ⊕ R)
  refine ⟨m, M.toSSM L w₀ e q, ?_, ⟨V, hV, fun I => ⟨?_, ?_, ?_, ?_⟩⟩, ?_⟩
  · obtain ⟨D, hD⟩ := hsolve
    refine ⟨fun v => D (decode w₀ q v), fun I => ?_⟩
    rw [M.toSSM_y L w₀ e q _ L le_rfl, ← hD I]
    simp only [decode_code]
  · intro ℓ s k h1 h2 _ h4
    obtain ⟨ha, hb⟩ := M.toSSM_segment L w₀ e q (T.stream I) h1 h2 s k
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · obtain ⟨r, rfl⟩ := e.surjective j
      rw [ha]
      convert hlin I ℓ s k r _ h1 h2 h4
    · rw [hb]
      exact haff I ℓ s k _ h1 h2 h4
  · intro ℓ t h2 h3 h4 h5
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · simp only [toSSM, Matrix.of_apply]
      split_ifs
      · exact h1
      · exact h0
    · rw [M.toSSM_h L w₀ e q _ h2 h3]
      exact haff I ℓ 0 t _ h2 h3 (by omega)
  · intro ℓ i _ _
    exact h0
  · intro ℓ t i hℓ h2 h3
    rw [M.toSSM_y L w₀ e q _ ℓ hℓ]
    simp only [code]
    rcases q.symm i with w | r
    · simp only [Sum.elim_inl]
      split_ifs
      · exact h1
      · exact h0
    · simp only [Sum.elim_inr]
      split_ifs with hL
      · have := haff I (ℓ + 1) (t - 1) 1 r (by omega) hL (by omega)
        simpa [aff, show t - 1 + 1 = t by omega] using this
      · exact h0
  · intro hd ℓ t v i j hij
    simp only [toSSM, Matrix.of_apply]
    convert hd ℓ t (decode w₀ q v) _ _ fun h => hij (e.symm.injective h).symm

end Lift

end Machine

end SSMComposition
