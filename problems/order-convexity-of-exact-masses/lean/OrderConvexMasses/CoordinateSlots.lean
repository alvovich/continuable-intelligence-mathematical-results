import OrderConvexMasses.FailureSyntax

/-! # Independent real coordinates for the universally and existentially quantified factors -/

namespace OrderConvexMasses.Syntax

open Matrix
open scoped ComplexOrder MatrixOrder
open LeanEval.ProgramVerification.RealClosedFieldQE
open RealAlgebraicEffective
open CompiledSyntax AlgebraicCodeSyntax
open RealAlgebraicEffective.FiniteQuantification
open AdiabaticPositivity.QE

def matrixSlot (s q : ℕ) : Fin s × Fin q × Fin q ≃ Fin (s * (q * q)) :=
  (Equiv.prodCongr (.refl (Fin s)) finProdFinEquiv).trans finProdFinEquiv

def arrayTerm {n : ℕ} (offset : ℕ) (i : Fin n) : ComplexTerm :=
  ⟨.var (offset + (finProdFinEquiv (i, (0 : Fin 2)) : Fin (n * 2))),
    .var (offset + (finProdFinEquiv (i, (1 : Fin 2)) : Fin (n * 2)))⟩

noncomputable def readArray {n : ℕ} (x : Fin (n * 2) → ℝ) (i : Fin n) : ℂ :=
  ⟨x (finProdFinEquiv (i,0)), x (finProdFinEquiv (i,1))⟩

theorem readArray_surjective (n : ℕ) : Function.Surjective (@readArray n) := by
  intro v
  let x (k : Fin (n * 2)) : ℝ :=
    let i := finProdFinEquiv.symm k
    if i.2 = 0 then (v i.1).re else (v i.1).im
  refine ⟨x, ?_⟩
  funext i
  apply Complex.ext
  · change x (finProdFinEquiv (i,0)) = (v i).re
    simp only [x, Equiv.symm_apply_apply, if_true]
  · change x (finProdFinEquiv (i,1)) = (v i).im
    have h : (1 : Fin 2) ≠ 0 := by decide
    simp only [x, Equiv.symm_apply_apply, h, if_false]

theorem prefixEnv_tail {n : ℕ} (x : Fin n → ℝ) (env : ℕ → ℝ) (i : ℕ) :
    prefixEnv x env (n + i) = env i := by
  rw [prefixEnv, dif_neg (by omega)]
  congr 1
  omega

theorem prefixEnv_own {n : ℕ} (x : Fin n → ℝ) (env : ℕ → ℝ) (i : Fin n) :
    prefixEnv x env i = x i := by
  rw [prefixEnv, dif_pos i.isLt]

theorem arrayTerm_eval_base {n : ℕ} (x : Fin (n * 2) → ℝ) (env : ℕ → ℝ) (i : Fin n) :
    (arrayTerm 0 i).eval (prefixEnv x env) = readArray x i := by
  refine Complex.ext ?_ ?_
  · change prefixEnv x env (0 + (finProdFinEquiv (i, 0) : Fin (n * 2))) =
        x (finProdFinEquiv (i, 0))
    simpa only [Nat.zero_add] using prefixEnv_own x env (finProdFinEquiv (i, 0))
  · change prefixEnv x env (0 + (finProdFinEquiv (i, 1) : Fin (n * 2))) =
        x (finProdFinEquiv (i, 1))
    simpa only [Nat.zero_add] using prefixEnv_own x env (finProdFinEquiv (i, 1))

theorem arrayTerm_eval_shift {n m : ℕ} (x : Fin n → ℝ) (env : ℕ → ℝ) (off : ℕ) (i : Fin m) :
    (arrayTerm (n + off) i).eval (prefixEnv x env) = (arrayTerm off i).eval env := by
  refine Complex.ext ?_ ?_
  · change prefixEnv x env ((n + off) + _) = env (off + _)
    rw [Nat.add_assoc, prefixEnv_tail]
  · change prefixEnv x env ((n + off) + _) = env (off + _)
    rw [Nat.add_assoc, prefixEnv_tail]

def factorTerms (s q off : ℕ) (i : Fin s) : Rect q q :=
  fun r c => arrayTerm off (matrixSlot s q (i,r,c))

noncomputable def readFactor {s q : ℕ} (x : Fin (s * (q * q) * 2) → ℝ)
    (i : Fin s) : Matrix (Fin q) (Fin q) ℂ :=
  fun r c => readArray x (matrixSlot s q (i,r,c))

theorem readFactor_surjective (s q : ℕ) : Function.Surjective (@readFactor s q) := by
  intro V
  obtain ⟨x,hx⟩ := readArray_surjective (s * (q*q))
    (fun j => let t := (matrixSlot s q).symm j; V t.1 t.2.1 t.2.2)
  refine ⟨x,?_⟩
  funext i
  ext r c
  change readArray x (matrixSlot s q (i,r,c)) = V i r c
  rw [hx]
  exact congrArg (fun t : Fin s × Fin q × Fin q => V t.1 t.2.1 t.2.2)
    ((matrixSlot s q).symm_apply_apply (i,r,c))

theorem factorTerms_eval_base {s q : ℕ} (x : Fin (s * (q * q) * 2) → ℝ) (env : ℕ → ℝ)
    (i : Fin s) : evalRect (factorTerms s q 0 i) (prefixEnv x env) = readFactor x i := by
  ext r c
  exact arrayTerm_eval_base x env (matrixSlot s q (i,r,c))

theorem factorTerms_eval_shift {n : ℕ} (s q off : ℕ) (i : Fin s)
    (x : Fin n → ℝ) (env : ℕ → ℝ) :
    evalRect (factorTerms s q (n + off) i) (prefixEnv x env) =
      evalRect (factorTerms s q off i) env := by
  ext r c
  exact arrayTerm_eval_shift x env off (matrixSlot s q (i,r,c))

theorem evalRect_rename_prefix {n r c : ℕ} (x : Fin n → ℝ) (env : ℕ → ℝ) (M : Rect r c) :
    evalRect (restrictTerms (n + ·) M) (prefixEnv x env) = evalRect M env := by
  rw [restrictTerms_eval, show prefixEnv x env ∘ (n + ·) = env from funext (prefixEnv_tail x env)]

theorem term_rename_prefix {n : ℕ} (x : Fin n → ℝ) (env : ℕ → ℝ) (M : TermData) :
    (RootEncoding.renameTerm (n + ·) M).raw.eval (prefixEnv x env) = M.raw.eval env := by
  rw [RootEncoding.renameTerm_eval,
    show prefixEnv x env ∘ (n + ·) = env from funext (prefixEnv_tail x env)]

theorem exists_surjective {A B : Type*} {f : A → B} (hf : Function.Surjective f)
    {P : B → Prop} : (∃ a, P (f a)) ↔ ∃ b, P b := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨f a, ha⟩
  · rintro ⟨b, hb⟩
    obtain ⟨a,rfl⟩ := hf b
    exact ⟨a,hb⟩

theorem forall_surjective {A B : Type*} {f : A → B} (hf : Function.Surjective f)
    {P : B → Prop} : (∀ a, P (f a)) ↔ ∀ b, P b := by
  constructor
  · intro h b
    obtain ⟨a,rfl⟩ := hf b
    exact h a
  · exact fun h a => h (f a)

end OrderConvexMasses.Syntax
