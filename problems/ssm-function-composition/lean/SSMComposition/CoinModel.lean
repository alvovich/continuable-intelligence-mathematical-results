import SSMComposition.CoinStatement
import SSMComposition.Diagonal

set_option autoImplicit false

/-!
# Families of machines

A finite family of machines over the same alphabets becomes a family of SSMs of the same width with
one decoder.
-/

namespace SSMComposition

open Matrix

namespace Machine

variable {R Y : Type}

/-- The full precision of the SSM of a machine all of whose interval summaries have entries in a set
`V` of at most `2 ^ p` reals containing `0` and `1`. -/
theorem toSSM_hasFullPrecision [DecidableEq R] (M : Machine R Y) (L : ℕ) {d m : ℕ} (w₀ : Y)
    (e : R ≃ Fin d) (q : Y ⊕ R ≃ Fin m) (T : Task) (p : ℕ) (V : Finset ℝ) (hV : V.card ≤ 2 ^ p)
    (h0 : 0 ∈ V) (h1 : 1 ∈ V)
    (hlin : ∀ I ℓ s k r r', M.lin (T.stream I) ℓ s (Pi.single r 1) k r' ∈ V)
    (haff : ∀ I ℓ s k r, M.aff (T.stream I) ℓ s k r ∈ V) :
    HasFullPrecision (M.toSSM L w₀ e q) T p := by
  classical
  refine ⟨V, hV, fun I => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro ℓ s k h1 h2 _ h4
    obtain ⟨ha, hb⟩ := M.toSSM_segment L w₀ e q (T.stream I) h1 h2 s k
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · obtain ⟨r, rfl⟩ := e.surjective j
      rw [ha]
      convert hlin I ℓ s k r _
    · rw [hb]
      exact haff I ℓ s k _
  · intro ℓ t h2 h3 h4 h5
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · simp only [toSSM, Matrix.of_apply]
      split_ifs
      · exact h1
      · exact h0
    · rw [M.toSSM_h L w₀ e q _ h2 h3]
      exact haff I ℓ 0 t _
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
      · have := haff I (ℓ + 1) (t - 1) 1 r
        simpa [aff, show t - 1 + 1 = t by omega] using this
      · exact h0

theorem toSSM_isDiagonal (M : Machine R Y) (L : ℕ) {d m : ℕ} (w₀ : Y) (e : R ≃ Fin d)
    (q : Y ⊕ R ≃ Fin m)
    (hd : ∀ ℓ t w r r', r ≠ r' → M.A ℓ t w (open Classical in Pi.single r 1) r' = 0) :
    (M.toSSM L w₀ e q).IsDiagonal := by
  classical
  intro ℓ t v i j hij
  simp only [toSSM, Matrix.of_apply]
  convert hd ℓ t (decode w₀ q v) _ _ fun h => hij (e.symm.injective h).symm

/-- A finite family of diagonal machines with bounded interval summaries and one decoder, right on
every instance with probability at least `2 / 3`, gives a randomised diagonal SSM. -/
theorem hasRandomDiagonal [Finite Y] [DecidableEq R] {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (M : Ω → Machine R Y) (L : ℕ) {d : ℕ} (w₀ : Y) (e : R ≃ Fin d) (T : Task) (p : ℕ)
    (V : Finset ℝ) (hV : V.card ≤ 2 ^ p) (h0 : 0 ∈ V) (h1 : 1 ∈ V)
    (hlin : ∀ ω I ℓ s k r r', (M ω).lin (T.stream I) ℓ s (Pi.single r 1) k r' ∈ V)
    (haff : ∀ ω I ℓ s k r, (M ω).aff (T.stream I) ℓ s k r ∈ V)
    (hd : ∀ ω ℓ t w r r', r ≠ r' → (M ω).A ℓ t w (Pi.single r 1) r' = 0) (D : Y → ℕ)
    (hsolve : ∀ I, 2 * Fintype.card Ω ≤ 3 * (Finset.univ.filter fun ω =>
      D ((M ω).y (T.stream I) L T.length) = T.answer I).card) :
    HasRandomDiagonal L d p T := by
  classical
  have : Finite R := Finite.of_equiv _ e.symm
  obtain ⟨m, ⟨q⟩⟩ := Finite.exists_equiv_fin (Y ⊕ R)
  refine ⟨Ω, inferInstance, inferInstance, m, fun ω => (M ω).toSSM L w₀ e q, fun ω => ?_,
    fun ω => ?_, fun v => D (decode w₀ q v), fun I => ?_⟩
  · refine toSSM_isDiagonal _ _ _ _ _ fun ℓ t w r r' hr => ?_
    convert hd ω ℓ t w r r' hr
  · exact toSSM_hasFullPrecision _ _ _ _ _ _ _ V hV h0 h1 (hlin ω) (haff ω)
  · convert hsolve I using 5
    rw [toSSM_y _ L w₀ e q _ L le_rfl]
    simp only [decode_code]

end Machine

end SSMComposition
