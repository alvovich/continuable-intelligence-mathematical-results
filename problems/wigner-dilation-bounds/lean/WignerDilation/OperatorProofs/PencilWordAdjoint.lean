import WignerDilation.OperatorProofs.PencilNormalizedWord

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

private theorem ofFn_rev_eq_reverse {κ : Type*} {n : ℕ} (f : Fin n → κ) :
    (List.ofFn fun i ↦ f i.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    exact Fin.ext (by change n - (i + 1) = n - 1 - i; omega)

private theorem conjTranspose_prod_eq_prod_reverse_of_hermitian {N : ℕ}
    (L : List (Matrix (Fin N) (Fin N) ℂ)) (hL : ∀ H ∈ L, H.IsHermitian) :
    L.prodᴴ = L.reverse.prod := by
  induction L with
  | nil => simp
  | cons G L ih =>
    have hG := hL G List.mem_cons_self
    have hTail (H : Matrix (Fin N) (Fin N) ℂ) (h : H ∈ L) := hL H (List.mem_cons_of_mem _ h)
    rw [List.prod_cons, Matrix.conjTranspose_mul, hG.eq, ih hTail, List.reverse_cons,
      List.prod_append, List.prod_singleton]

/-- Conjugation of the normalized trace reverses exactly the colored word. -/
theorem star_normalizedGUEWord_eq_reverse {d N m : ℕ}
    (g : Fin d × (Fin N × Fin N) → ℝ) (c : Fin (m + 1) → Fin d) :
    star (normalizedGUEWord g c) = normalizedGUEWord g (fun j ↦ c j.rev) := by
  unfold normalizedGUEWord
  rw [star_mul]
  have hNorm : star ((N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
    change (starRingEnd ℂ) ((N : ℂ)⁻¹) = _
    rw [map_inv₀, map_natCast]
  rw [hNorm, ← Matrix.trace_conjTranspose, mul_comm _ ((N : ℂ)⁻¹)]
  let f (j : Fin (m + 1)) := gueMatrix (fun q ↦ g (c j, q))
  change (N : ℂ)⁻¹ * Matrix.trace (List.ofFn f).prodᴴ =
    (N : ℂ)⁻¹ * Matrix.trace (List.ofFn fun j ↦ f j.rev).prod
  rw [ofFn_rev_eq_reverse]
  apply congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ (N : ℂ)⁻¹ * Matrix.trace M)
  apply conjTranspose_prod_eq_prod_reverse_of_hermitian
  intro H hH
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hH
  exact gueMatrix_isHermitian _

/-- Every actual normalized trace word is integrable on the finite Gaussian law. -/
theorem integrable_normalizedGUEWord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d N m : ℕ}
    (g : Fin d × (Fin N × Fin N) → Ω → ℝ)
    (hg : ∀ j, HasLaw (g j) (gaussianReal 0 1) μ)
    (c : Fin (m + 1) → Fin d) :
    Integrable (fun ω ↦ normalizedGUEWord (fun j ↦ g j ω) c) μ := by
  unfold normalizedGUEWord
  simp_rw [trace_matrix_word_paths]
  refine (integrable_finsetSum _ fun x _ ↦ ?_).const_mul _
  exact integrable_gue_entry_product g hg c x (fun j ↦ x (finRotate (m + 1) j))

end WignerDilation.OperatorProofs
