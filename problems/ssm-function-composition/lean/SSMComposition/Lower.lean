import SSMComposition.Adversary
import SSMComposition.Sanity

set_option autoImplicit false

/-!
# The deterministic lower bound

The interval summaries of the blocks of the stream have the dependence required by the adversary:
the summary of layer `ℓ` on a block is a function of the tokens of the block and of the summaries of
the lower layers on the earlier blocks.
-/

namespace SSMComposition

open Matrix

namespace SSM

variable {L d m : ℕ} (S : SSM L d m)

theorem h_succ (x : ℕ → ℕ) (ℓ t : ℕ) :
    S.h x ℓ (t + 1) = S.A ℓ (t + 1) (S.y x (ℓ - 1) (t + 1)) *ᵥ S.h x ℓ t +
      S.B ℓ (t + 1) (S.y x (ℓ - 1) (t + 1)) *ᵥ S.y x (ℓ - 1) (t + 1) := rfl

theorem y_succ (x : ℕ → ℕ) (ℓ t : ℕ) :
    S.y x (ℓ + 1) t = S.out (ℓ + 1) t (S.h x (ℓ + 1) t) (S.y x ℓ t) := rfl

/-- On an interval with the same tokens and the same incoming states of the layers below `n`, the
outputs of the layers below `n` agree. -/
theorem y_congr {x x' : ℕ → ℕ} {s k n : ℕ} (hx : ∀ j < k, x (s + j + 1) = x' (s + j + 1))
    (hh : ∀ ℓ < n, S.h x (ℓ + 1) s = S.h x' (ℓ + 1) s) :
    ∀ ℓ ≤ n, ∀ j < k, S.y x ℓ (s + j + 1) = S.y x' ℓ (s + j + 1) := by
  intro ℓ
  induction ℓ with
  | zero => intro _ j hj; simp only [y, hx j hj]
  | succ ℓ ih =>
    intro hℓ j hj
    have hy := ih (by omega)
    have hst : ∀ i ≤ k, S.h x (ℓ + 1) (s + i) = S.h x' (ℓ + 1) (s + i) := by
      intro i
      induction i with
      | zero => exact fun _ => hh ℓ (by omega)
      | succ i it =>
        intro hi
        rw [← add_assoc, h_succ, h_succ, it (by omega), Nat.add_sub_cancel, hy i (by omega)]
    rw [y_succ, y_succ, hy j hj, add_assoc, hst (j + 1) (by omega)]

theorem segment_congr {x x' : ℕ → ℕ} {s ℓ : ℕ} :
    ∀ k, (∀ j < k, S.y x (ℓ - 1) (s + j + 1) = S.y x' (ℓ - 1) (s + j + 1)) →
      S.segment x ℓ s k = S.segment x' ℓ s k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [segment, segment_congr k fun j hj => h j (by omega), h k (by omega)]

end SSM

/-- The time before block `i`; block `0` is the first token. -/
def blockStart (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => 1 + i * N

/-- The length of block `i`. -/
def blockLength (N : ℕ) : ℕ → ℕ
  | 0 => 1
  | _ + 1 => N

theorem blockStart_succ (N i : ℕ) : blockStart N (i + 1) = blockStart N i + blockLength N i := by
  cases i with
  | zero => simp [blockStart, blockLength]
  | succ i => simp only [blockStart, blockLength]; ring

namespace SSM

variable {L d m : ℕ} (S : SSM L d m)

/-- The summary of layer `ℓ + 1` on block `i` of a stream: the composed affine map of the block. -/
noncomputable def blockSummary (N : ℕ) (x : ℕ → ℕ) (ℓ i : ℕ) :
    Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) :=
  S.segment x (ℓ + 1) (blockStart N i) (blockLength N i)

/-- The state of a layer before block `i` is a function of its summaries on the earlier blocks. -/
theorem state_congr (N : ℕ) {x x' : ℕ → ℕ} (n i : ℕ)
    (h : ∀ ℓ < n, ∀ i' < i, S.blockSummary N x ℓ i' = S.blockSummary N x' ℓ i') :
    ∀ ℓ < n, S.h x (ℓ + 1) (blockStart N i) = S.h x' (ℓ + 1) (blockStart N i) := by
  induction i with
  | zero => intro _ _; rfl
  | succ i ih =>
    intro ℓ hℓ
    rw [blockStart_succ, scan_add, scan_add, ih (fun ℓ hℓ i' hi' => h ℓ hℓ i' (by omega)) ℓ hℓ]
    have := h ℓ hℓ i (by omega)
    simp only [blockSummary] at this
    rw [this]

/-- The summary of a layer on block `i` is a function of the tokens of the block and of the
summaries of the lower layers on the earlier blocks. -/
theorem blockSummary_congr (N : ℕ) {x x' : ℕ → ℕ} (ℓ i : ℕ)
    (hx : ∀ j < blockLength N i, x (blockStart N i + j + 1) = x' (blockStart N i + j + 1))
    (h : ∀ ℓ' < ℓ, ∀ i' < i, S.blockSummary N x ℓ' i' = S.blockSummary N x' ℓ' i') :
    S.blockSummary N x ℓ i = S.blockSummary N x' ℓ i := by
  refine S.segment_congr _ fun j hj => ?_
  rw [Nat.add_sub_cancel]
  exact S.y_congr hx (S.state_congr N ℓ i h) ℓ le_rfl j hj

/-- The outputs at the last time of block `i` are a function of the token at this time and of all
summaries of the blocks up to `i`. -/
theorem output_congr (N : ℕ) {x x' : ℕ → ℕ} (n i : ℕ)
    (hx : x (blockStart N (i + 1)) = x' (blockStart N (i + 1)))
    (h : ∀ ℓ < n, ∀ i' ≤ i, S.blockSummary N x ℓ i' = S.blockSummary N x' ℓ i') :
    ∀ ℓ ≤ n, S.y x ℓ (blockStart N (i + 1)) = S.y x' ℓ (blockStart N (i + 1)) := by
  have hst := S.state_congr N n (i + 1) fun ℓ hℓ i' hi' => h ℓ hℓ i' (by omega)
  intro ℓ
  induction ℓ with
  | zero => intro _; simp only [SSM.y, hx]
  | succ ℓ ih => intro hℓ; rw [S.y_succ, S.y_succ, ih (by omega), hst ℓ (by omega)]

end SSM

/-- The instance of the Boolean composition task carried by a family of tables. -/
def tableInstance {N : ℕ} (k : ℕ) (o u : Fin N) (f : ℕ → Fin N → Fin N) :
    (booleanComposition N k).Instance :=
  (f 0 o, fun i => f (i + 1), fun j => decide (f (k + 1) j = u))

theorem tableInstance_stream {N k : ℕ} (o u : Fin N) (f f' : ℕ → Fin N → Fin N) {i : ℕ}
    (hi : i ≤ k + 1) (hf : f i = f' i) (j : ℕ) (hj : j < blockLength N i) :
    (booleanComposition N k).stream (tableInstance k o u f) (blockStart N i + j + 1) =
      (booleanComposition N k).stream (tableInstance k o u f') (blockStart N i + j + 1) := by
  cases i with
  | zero =>
    have : j = 0 := by simp only [blockLength] at hj; omega
    subst this
    simp only [booleanComposition, tableInstance, blockStart, tableStream]
    rw [if_pos (by omega), if_pos (by omega), hf]
  | succ i =>
    simp only [blockLength] at hj
    have ht : blockStart N (i + 1) + j + 1 = 2 + i * N + j := by simp only [blockStart]; ring
    simp only [booleanComposition, tableInstance, ht, tableStream_entry _ _ _ _ _ hj, hj, hf]
    by_cases hik : i < k
    · simp [hik]
    · have : i = k := by omega
      subst this
      simp [hf]

theorem pointer_eq_walk {N k : ℕ} (o u : Fin N) (f : ℕ → Fin N → Fin N) :
    ∀ i ≤ k, pointer (tableInstance k o u f).1 (tableInstance k o u f).2.1 i =
      Adversary.walk o f (i + 1)
  | 0, _ => rfl
  | i + 1, hi => by
    rw [pointer, dif_pos (by omega), pointer_eq_walk o u f i (by omega)]
    rfl

open Classical in
/-- If the interval summaries of an SSM with `1 ≤ L ≤ k + 1` layers solving the Boolean composition
task lie in a set of at most `2 ^ c` affine maps, then `N ≤ 2 c L + 1`. -/
theorem lower_core {L d m N k c : ℕ} (S : SSM L d m) (hL : 1 ≤ L) (hLk : L ≤ k + 1)
    (hS : Solves S (booleanComposition N k))
    (V : Finset (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ))) (hc : V.card ≤ 2 ^ c)
    (hV : ∀ I ℓ s j, 1 ≤ ℓ → ℓ ≤ L → 1 ≤ j → s + j ≤ (booleanComposition N k).length →
      S.segment ((booleanComposition N k).stream I) ℓ s j ∈ V) :
    N ≤ 2 * c * L + 1 := by
  by_contra hcon
  have hN : 2 * (c * L + 1) ≤ N := by
    rw [mul_assoc] at hcon
    omega
  have hN2 : 2 ≤ N := by omega
  let z : Fin N := ⟨0, by omega⟩
  let u : Fin N := ⟨1, by omega⟩
  let e : Fin N := ⟨N - 1, by omega⟩
  have hzu : z ≠ u := by simp [z, u, Fin.ext_iff]
  let str : (ℕ → Fin N → Fin N) → ℕ → ℕ := fun f =>
    (booleanComposition N k).stream (tableInstance k z u f)
  let σ : ℕ → ℕ → (ℕ → Fin N → Fin N) → Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) := fun ℓ i f =>
    S.blockSummary N (str f) ℓ i
  have dep : ∀ ℓ, ∀ i ≤ k + 1, ∀ f f', f i = f' i →
      (∀ ℓ' < ℓ, ∀ i' < i, σ ℓ' i' f = σ ℓ' i' f') → σ ℓ i f = σ ℓ i f' := fun ℓ i hi f f' hf h =>
    S.blockSummary_congr N ℓ i (fun j hj => tableInstance_stream z u f f' hi hf j hj) h
  have hmemV : ∀ ℓ < L, ∀ i ≤ k + 1, ∀ f, σ ℓ i f ∈ V := by
    intro ℓ hℓ i hi f
    refine hV _ _ _ _ (by omega) (by omega) ?_ ?_
    · cases i <;> simp only [blockLength] <;> omega
    · rw [← blockStart_succ]
      simp only [blockStart, booleanComposition]
      have := Nat.mul_le_mul hi (le_refl N)
      omega
  obtain ⟨f, f', hσ, hconst, hpre, hf, hf', he, hne⟩ := Adversary.exists_confusion σ L (k + 1) c hL
    hLk dep V hmemV hc hN z u e z hzu
  -- equal outputs
  have hn : (booleanComposition N k).length = blockStart N (k + 1) + (N - 1) + 1 := by
    simp only [booleanComposition, blockStart, add_mul, one_mul]
    omega
  have hnb : blockStart N (k + 1) + (N - 1) + 1 = blockStart N (k + 2) := by
    rw [blockStart_succ N (k + 1)]
    simp only [blockLength]
    omega
  have htok : str f (blockStart N (k + 2)) = str f' (blockStart N (k + 2)) := by
    have ht : blockStart N (k + 2) = 2 + k * N + (N - 1) := by
      simp only [blockStart, add_mul, one_mul]
      omega
    have hlt : N - 1 < N := by omega
    simp only [str, booleanComposition, tableInstance, ht, tableStream_entry _ _ _ _ _ hlt,
      lt_irrefl, hlt, false_and, dite_false, dite_true]
    have he' : f (k + 1) ⟨N - 1, hlt⟩ = f' (k + 1) ⟨N - 1, hlt⟩ := he
    rw [he']
  have hy := S.output_congr N L (k + 1) htok fun ℓ hℓ i hi => hσ ℓ hℓ i (by omega)
  obtain ⟨dec, hdec⟩ := hS
  have h1 := hdec (tableInstance k z u f)
  have h2 := hdec (tableInstance k z u f')
  have h3 : (booleanComposition N k).answer (tableInstance k z u f) =
      (booleanComposition N k).answer (tableInstance k z u f') := by
    rw [← h1, ← h2, hn, hnb]
    exact congrArg dec (hy L le_rfl)
  simp only [booleanComposition] at h3
  rw [pointer_eq_walk z u f k le_rfl, pointer_eq_walk z u f' k le_rfl,
    ← Adversary.walk_congr z hpre] at h3
  simp only [tableInstance] at h3
  rcases hf (Adversary.walk z f (k + 1)) with ha | ha <;>
    rcases hf' (Adversary.walk z f (k + 1)) with hb | hb
  · exact hne (ha.trans hb.symm)
  · simp [ha, hb, hzu] at h3
  · simp [ha, hb, hzu] at h3
  · exact hne (ha.trans hb.symm)

/-- A Boolean composition instance is a composition instance with a Boolean last table. -/
theorem boolean_of_composition {N k : ℕ} (hN : 2 ≤ N) (I : (booleanComposition N k).Instance) :
    ∃ J : (composition N (k + 1)).Instance,
      (∀ t ≤ (composition N (k + 1)).length,
        (composition N (k + 1)).stream J t = (booleanComposition N k).stream I t) ∧
      (composition N (k + 1)).answer J = (booleanComposition N k).answer I := by
  obtain ⟨a, f, g⟩ := I
  let b : Bool → Fin N := fun v => if v then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hb : ∀ v, (b v : ℕ) = v.toNat := by rintro (_ | _) <;> simp [b]
  let f' : Fin (k + 1) → Fin N → Fin N := fun i j =>
    if hi : (i : ℕ) < k then f ⟨i, hi⟩ j else b (g j)
  refine ⟨(a, f'), ?_, ?_⟩
  · intro t ht
    simp only [composition] at ht
    simp only [composition, booleanComposition, tableStream]
    by_cases ht1 : t ≤ 1
    · rw [if_pos ht1, if_pos ht1]
    have hj : (t - 2) % N < N := Nat.mod_lt _ (by omega)
    have hi : (t - 2) / N < k + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      omega
    rw [if_neg ht1, if_neg ht1, dif_pos ⟨hi, hj⟩]
    by_cases hik : (t - 2) / N < k
    · simp [f', hik, hj]
    · simp [f', hik, hj, hb]
  · have hp : ∀ i ≤ k, pointer a f' i = pointer a f i := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        rw [pointer, pointer, dif_pos (by omega), dif_pos (by omega), ih (by omega)]
        simp [f', show i < k by omega]
    simp only [composition, booleanComposition]
    rw [pointer, dif_pos (by omega), hp k le_rfl]
    simp only [f', lt_irrefl, dite_false, hb]

open Classical in
/-- The lower bound for the composition task. -/
theorem lower_composition {L d m N K c : ℕ} (S : SSM L d m) (hL : 1 ≤ L) (hLK : L ≤ K)
    (hS : Solves S (composition N K))
    (V : Finset (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ))) (hc : V.card ≤ 2 ^ c)
    (hV : ∀ I ℓ s j, 1 ≤ ℓ → ℓ ≤ L → 1 ≤ j → s + j ≤ (composition N K).length →
      S.segment ((composition N K).stream I) ℓ s j ∈ V) :
    N ≤ 2 * c * L + 1 := by
  by_cases hN : 2 ≤ N
  swap
  · omega
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  have hy : ∀ x x' : ℕ → ℕ, (∀ t ≤ (composition N (k + 1)).length, x t = x' t) →
      ∀ ℓ t, 1 ≤ t → t ≤ (composition N (k + 1)).length → S.y x ℓ t = S.y x' ℓ t := by
    intro x x' h ℓ t h1 ht
    have := S.y_congr (x := x) (x' := x') (s := 0) (k := (composition N (k + 1)).length) (n := ℓ)
      (fun j hj => h _ (by omega)) (fun _ _ => rfl) ℓ le_rfl (t - 1) (by omega)
    rwa [show 0 + (t - 1) + 1 = t by omega] at this
  have hlen : (composition N (k + 1)).length = (booleanComposition N k).length := rfl
  refine lower_core S hL hLK ?_ V hc ?_
  · obtain ⟨dec, hdec⟩ := hS
    refine ⟨dec, fun I => ?_⟩
    obtain ⟨J, hJ, hJa⟩ := boolean_of_composition hN I
    rw [← hJa, ← hdec J, ← hlen,
      hy _ _ hJ L _ (by simp only [composition]; omega) le_rfl]
  · intro I ℓ s j h1 h2 h3 h4
    obtain ⟨J, hJ, -⟩ := boolean_of_composition hN I
    rw [← S.segment_congr j fun i hi => hy _ _ hJ (ℓ - 1) _ (by omega) (by omega)]
    exact hV J ℓ s j h1 h2 h3 h4

open Classical in
/-- Affine maps with entries in `V`. -/
theorem exists_summaries {d : ℕ} (V : Finset ℝ) {p : ℕ} (hV : V.card ≤ 2 ^ p) :
    ∃ W : Finset (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)),
      W.card ≤ 2 ^ ((d ^ 2 + d) * p) ∧
      ∀ q, (∀ i j, q.1 i j ∈ V) → (∀ i, q.2 i ∈ V) → q ∈ W := by
  refine ⟨((Fintype.piFinset fun _ : Fin d => Fintype.piFinset fun _ : Fin d => V) ×ˢ
    Fintype.piFinset fun _ : Fin d => V).image fun q => (Matrix.of q.1, q.2), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    simp only [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← pow_mul, ← pow_add, mul_comm _ p, pow_mul, sq]
    exact Nat.pow_le_pow_left hV _
  · intro q h1 h2
    refine Finset.mem_image.mpr ⟨(Matrix.of.symm q.1, q.2), ?_, rfl⟩
    simp only [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨h1, h2⟩

open Classical in
/-- Diagonal affine maps with entries in `V`. -/
theorem exists_diagonal_summaries {d : ℕ} (V : Finset ℝ) {p : ℕ} (hV : V.card ≤ 2 ^ p) :
    ∃ W : Finset (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)),
      W.card ≤ 2 ^ (2 * d * p) ∧
      ∀ q, q.1.IsDiag → (∀ i j, q.1 i j ∈ V) → (∀ i, q.2 i ∈ V) → q ∈ W := by
  refine ⟨((Fintype.piFinset fun _ : Fin d => V) ×ˢ
    Fintype.piFinset fun _ : Fin d => V).image fun q => (Matrix.diagonal q.1, q.2), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    simp only [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← pow_add, mul_comm _ p, pow_mul, two_mul]
    exact Nat.pow_le_pow_left hV _
  · intro q hd h1 h2
    refine Finset.mem_image.mpr ⟨(Matrix.diag q.1, q.2), ?_, ?_⟩
    · simp only [Finset.mem_product, Fintype.mem_piFinset]
      exact ⟨fun i => h1 i i, h2⟩
    · simp only [hd.diagonal_diag]

theorem SSM.segment_isDiag {L d m : ℕ} {S : SSM L d m} (hS : S.IsDiagonal) (x : ℕ → ℕ) (ℓ s : ℕ) :
    ∀ k, (S.segment x ℓ s k).1.IsDiag
  | 0 => Matrix.isDiag_one
  | k + 1 => by
    have h1 := (hS ℓ (s + k + 1) (S.y x (ℓ - 1) (s + k + 1))).diagonal_diag
    have h2 := (SSM.segment_isDiag hS x ℓ s k).diagonal_diag
    simp only [segment]
    rw [← h1, ← h2, Matrix.diagonal_mul_diagonal]
    exact Matrix.isDiag_diagonal _

theorem main_depth : DepthStatement := by
  intro K L N d m p S hL hLK hS hp
  obtain ⟨V, hV, h⟩ := hp
  obtain ⟨W, hW, hW'⟩ := exists_summaries (d := d) V hV
  have := lower_composition S hL hLK hS W hW fun I ℓ s j h1 h2 h3 h4 =>
    hW' _ (h I ℓ s j h1 h2 h3 h4).1 (h I ℓ s j h1 h2 h3 h4).2
  calc N ≤ _ := this
    _ = _ := by ring

theorem square_lower {k N d m p : ℕ} (S : SSM (k + 1) d m)
    (hS : Solves S (booleanComposition N k)) (hp : HasPrecision S (booleanComposition N k) p) :
    N ≤ 2 * (k + 1) * (d ^ 2 + d) * p + 1 := by
  obtain ⟨V, hV, h⟩ := hp
  obtain ⟨W, hW, hW'⟩ := exists_summaries (d := d) V hV
  have := lower_core S (by omega) le_rfl hS W hW fun I ℓ s j h1 h2 h3 h4 =>
    hW' _ (h I ℓ s j h1 h2 h3 h4).1 (h I ℓ s j h1 h2 h3 h4).2
  calc N ≤ _ := this
    _ = _ := by ring

theorem diagonal_lower {K L N d m p : ℕ} (S : SSM L d m) (hd : S.IsDiagonal) (hL : 1 ≤ L)
    (hLK : L ≤ K) (hS : Solves S (composition N K)) (hp : HasPrecision S (composition N K) p) :
    N ≤ 4 * L * d * p + 1 := by
  obtain ⟨V, hV, h⟩ := hp
  obtain ⟨W, hW, hW'⟩ := exists_diagonal_summaries (d := d) V hV
  have := lower_composition S hL hLK hS W hW fun I ℓ s j h1 h2 h3 h4 =>
    hW' _ (S.segment_isDiag hd _ _ _ _) (h I ℓ s j h1 h2 h3 h4).1 (h I ℓ s j h1 h2 h3 h4).2
  calc N ≤ _ := this
    _ = _ := by ring

end SSMComposition
