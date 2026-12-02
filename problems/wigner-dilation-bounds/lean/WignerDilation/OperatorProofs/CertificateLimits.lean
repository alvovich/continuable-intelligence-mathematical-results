import WignerDilation.OperatorProofs.CompactSupport

/-! # Passing optimal support certificates to a limit -/

open Filter Metric Set TopologicalSpace
open scoped Topology

namespace WignerDilation.OperatorProofs

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [FirstCountableTopology B]

/-- Compact sublevels and approximate recovery of feasible support certificates give
convergence of the realized support value in any fixed direction. -/
theorem tendsto_levelSupport_of_certificates {K : ℕ → NonemptyCompacts E}
    {L : NonemptyCompacts E} (f : E →L[ℝ] ℝ)
    (trace : B → ℝ) (htrace : Continuous trace)
    (P : ℕ → B → Prop) (Q : B → Prop)
    (exactK : ∀ k r, levelSupport (K k) f ≤ r ↔ ∃ b, P k b ∧ trace b ≤ r)
    (exactL : ∀ r, levelSupport L f ≤ r ↔ ∃ b, Q b ∧ trace b ≤ r)
    (bounded : ∀ r, ∃ C : Set B, IsCompact C ∧
      ∀ᶠ k in atTop, ∀ b, P k b → trace b ≤ r → b ∈ C)
    (preserves : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ b : ℕ → B, ∀ b₀ : B,
      Tendsto b atTop (𝓝 b₀) → (∀ᶠ j in atTop, P (φ j) (b j)) → Q b₀)
    (recovers : ∀ b, Q b → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, ∃ c, P k c ∧ trace c < trace b + ε) :
    Tendsto (fun n => levelSupport (K n) f) atTop (𝓝 (levelSupport L f)) := by
  let s := levelSupport L f
  obtain ⟨b₀, hQ₀, tr₀⟩ := (exactL s).mp le_rfl
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu : ∀ᶠ k in atTop, levelSupport (K k) f < s + ε :=
    (recovers b₀ hQ₀ ε hε).mono fun k ⟨b, pos, tr⟩ => by
      have hs := (exactK k (trace b)).mpr ⟨b, pos, le_rfl⟩
      linarith
  have hl : ∀ᶠ k in atTop, s - ε < levelSupport (K k) f := by
    by_contra h
    have often : ∃ᶠ k in atTop, levelSupport (K k) f ≤ s - ε := by
      simpa only [not_lt] using Filter.not_eventually.mp h
    obtain ⟨C, compact, bound⟩ := bounded (s - ε)
    choose b hb hbt using fun k => (exactK k (levelSupport (K k) f)).mp le_rfl
    let D := C ∩ {x | trace x ≤ s - ε}
    have hD : IsCompact D := compact.inter_right (isClosed_le htrace continuous_const)
    have oftenD : ∃ᶠ k in atTop, b k ∈ D :=
      (often.and_eventually bound).mono fun k ⟨small, admissible⟩ =>
        ⟨admissible (b k) (hb k) ((hbt k).trans small), (hbt k).trans small⟩
    obtain ⟨c, hc, φ, hφ, tend⟩ := hD.tendsto_subseq' oftenD
    have q := preserves φ hφ (b ∘ φ) c tend (Eventually.of_forall fun j => hb (φ j))
    have hs := (exactL (s - ε)).mpr ⟨c, q, hc.2⟩
    linarith
  filter_upwards [hl, hu] with k lo hi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end WignerDilation.OperatorProofs
