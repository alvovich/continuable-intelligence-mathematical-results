import OrderConvexMasses.CoordinateSlots

/-! # Executable real-algebraic decision of order convexity -/

namespace OrderConvexMasses.Syntax

open Matrix
open scoped ComplexOrder MatrixOrder
open LeanEval.ProgramVerification.RealClosedFieldQE
open RealAlgebraicEffective
open CompiledSyntax AlgebraicCodeSyntax
open RealAlgebraicEffective.FiniteQuantification
open AdiabaticPositivity.QE

private def allAbsent {k s q : ℕ} (F : Fin k → Fin s → Rect q q) (Y : Fin k → TermData)
    (i₀ : Fin s) (Z : Rect q q) : FormulaData :=
  let m := s * (q*q) * 2
  let W := factorTerms s q 0
  closeAll m (.imp (phi (fun j i => restrictTerms (m + ·) (F j i))
    (fun j => RootEncoding.renameTerm (m + ·) (Y j)) W)
    (.imp (rectEq (gramTerms (W i₀)) (restrictTerms (m + ·) Z)) .fals))

private theorem allAbsent_holds {k s q : ℕ} (F : Fin k → Fin s → Rect q q)
    (Y : Fin k → TermData) (i₀ : Fin s) (Z : Rect q q) (env : ℕ → ℝ) :
    (allAbsent F Y i₀ Z).raw.Holds env ↔
      ∀ W : Fin s → Matrix (Fin q) (Fin q) ℂ,
        Represents (fun j i => evalRect (F j i) env) (fun j => (Y j).raw.eval env)
          (fun i => (W i)ᴴ * W i) → (W i₀)ᴴ * W i₀ ≠ evalRect Z env := by
  rw [allAbsent, closeAll_holds]
  change (∀ x : Fin (s * (q*q) * 2) → ℝ,
    (phi (fun j i => restrictTerms (s * (q*q) * 2 + ·) (F j i))
      (fun j => RootEncoding.renameTerm (s * (q*q) * 2 + ·) (Y j))
      (factorTerms s q 0)).raw.Holds (prefixEnv x env) →
    ¬ (rectEq (gramTerms (factorTerms s q 0 i₀))
      (restrictTerms (s * (q*q) * 2 + ·) Z)).raw.Holds (prefixEnv x env)) ↔ _
  simp only [phi_holds, rectEq_holds, eval_gramTerms,
    evalRect_rename_prefix, term_rename_prefix, factorTerms_eval_base]
  constructor
  · intro h W
    obtain ⟨r,rfl⟩ := readFactor_surjective s q W
    exact h r
  · exact fun h x => h (readFactor x)

private def fullBody {k s q : ℕ} (F : Fin k → Fin s → Rect q q) (Y : Fin k → TermData)
    (i₀ : Fin s) (U V : Fin s → Rect q q) (u : Fin q → ComplexTerm) (K : Rect q q) :
    FormulaData :=
  let Z := updatedTerms (U i₀) u
  conjunctionData (phi F Y U) (conjunctionData (phi F Y V)
    (conjunctionData (rectEq (gapTerms (V i₀) Z) (gramTerms K)) (allAbsent F Y i₀ Z)))

private theorem fullBody_holds {k s q : ℕ} (F : Fin k → Fin s → Rect q q) (Y : Fin k → TermData)
    (i₀ : Fin s) (U V : Fin s → Rect q q) (u : Fin q → ComplexTerm) (K : Rect q q)
    (env : ℕ → ℝ) :
    (fullBody F Y i₀ U V u K).raw.Holds env ↔
      let A := fun i => evalRect (U i) env
      let B := fun i => evalRect (V i) env
      let v := fun j => (u j).eval env
      let R := evalRect K env
      let Z := (A i₀)ᴴ * A i₀ + outer v
      let F' := fun j i => evalRect (F j i) env
      let Y' := fun j => (Y j).raw.eval env
      Represents F' Y' (fun i => (A i)ᴴ * A i) ∧ Represents F' Y' (fun i => (B i)ᴴ * B i) ∧
        (B i₀)ᴴ * B i₀ - Z = Rᴴ * R ∧
        ∀ W : Fin s → Matrix (Fin q) (Fin q) ℂ,
          Represents F' Y' (fun i => (W i)ᴴ * W i) → (W i₀)ᴴ * W i₀ ≠ Z := by
  simp only [fullBody, AlgebraicCode.conjunction_holds, phi_holds, rectEq_holds, allAbsent_holds,
    eval_gapTerms, eval_gramTerms, eval_updatedTerms]

def failureFormula {k s q : ℕ} (F : Fin k → Fin s → Rect q q) (Y : Fin k → TermData)
    (i₀ : Fin s) : FormulaData :=
  let m := s * (q*q) * 2
  let d := q * 2
  let a := 1 * (q*q) * 2
  let z := a + (d + (m + (m + 0)))
  let U := factorTerms s q (a + (d + (m + 0)))
  let V := factorTerms s q (a + (d + 0))
  let u := arrayTerm (a + 0)
  let K := factorTerms 1 q 0 0
  close m (close m (close d (close a (fullBody
    (fun j i => restrictTerms (z + ·) (F j i))
    (fun j => RootEncoding.renameTerm (z + ·) (Y j)) i₀ U V u K))))

private theorem eval_shift_matrices {a b c d r q : ℕ} (v₀ : Fin a → ℝ) (v₁ : Fin b → ℝ)
    (v₂ : Fin c → ℝ) (v₃ : Fin d → ℝ) (env : ℕ → ℝ) (M : Rect r q) :
    evalRect (restrictTerms ((a + (b + (c + (d + 0)))) + ·) M)
        (prefixEnv v₀ (prefixEnv v₁ (prefixEnv v₂ (prefixEnv v₃ env)))) = evalRect M env := by
  rw [restrictTerms_eval]
  congr 1
  funext i
  simp only [Function.comp_apply, add_zero, add_assoc, prefixEnv_tail]

private theorem eval_shift_real {a b c d : ℕ} (v₀ : Fin a → ℝ) (v₁ : Fin b → ℝ)
    (v₂ : Fin c → ℝ) (v₃ : Fin d → ℝ) (env : ℕ → ℝ) (M : TermData) :
    (RootEncoding.renameTerm ((a + (b + (c + (d + 0)))) + ·) M).raw.eval
        (prefixEnv v₀ (prefixEnv v₁ (prefixEnv v₂ (prefixEnv v₃ env)))) = M.raw.eval env := by
  rw [RootEncoding.renameTerm_eval]
  congr 1
  funext i
  simp only [Function.comp_apply, add_zero, add_assoc, prefixEnv_tail]

set_option maxHeartbeats 1000000 in
-- Each coordinate binder represents all complex witnesses of its associated shape.
theorem failureFormula_holds {k s q : ℕ} (F : Fin k → Fin s → Rect q q)
    (Y : Fin k → TermData) (i₀ : Fin s) (env : ℕ → ℝ) :
    (failureFormula F Y i₀).raw.Holds env ↔
      ¬ OrderConvex (massSet (fun j i => evalRect (F j i) env)
        (fun j => (Y j).raw.eval env) i₀) := by
  rw [failureFormula, failure_iff_gram]
  simp only [close_holds, fullBody_holds, eval_shift_matrices, eval_shift_real,
    factorTerms_eval_shift, factorTerms_eval_base, arrayTerm_eval_shift, arrayTerm_eval_base]
  constructor
  · rintro ⟨x,y,u,w,h⟩
    exact ⟨readFactor x,readFactor y,readArray u,(@readFactor 1 q w) 0,h⟩
  · rintro ⟨U,V,u,K,h⟩
    obtain ⟨x,rfl⟩ := readFactor_surjective s q U
    obtain ⟨y,rfl⟩ := readFactor_surjective s q V
    obtain ⟨v,rfl⟩ := readArray_surjective q u
    obtain ⟨w,hw⟩ := readFactor_surjective 1 q (fun _ => K)
    exact ⟨x,y,v,w,by rw [hw]; exact h⟩

end OrderConvexMasses.Syntax
