import Mathlib.Analysis.InnerProductSpace.Reproducing

/-! Canonical features of a positive operator-valued kernel. -/

open scoped Topology

namespace UnitaryDilation

noncomputable section
variable {𝕜 X V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
variable (K : Matrix X X (V →L[𝕜] V)) [Fact K.PosSemidef]

/-- The complete feature space constructed from a positive operator-valued kernel. -/
abbrev KernelSpace := RKHS.OfKernel K

/-- The canonical bounded feature map at a time. -/
def kernelFeature (x : X) : V →L[𝕜] KernelSpace K :=
  RKHS.kerFun (KernelSpace K) x

/-- The canonical features factor the given operator-valued kernel. -/
lemma kernel_factorization (x y : X) :
    K x y = (kernelFeature K x).adjoint.comp (kernelFeature K y) := by
  change K x y = RKHS.kernel (KernelSpace K) x y
  rw [RKHS.OfKernel.kernel_ofKernel]

/-- The canonical feature span is dense, without cardinal-dimension assumptions. -/
lemma kernelFeature_dense :
    (Submodule.span 𝕜
      (Set.range (fun p : X × V => kernelFeature K p.1 p.2))).topologicalClosure = ⊤ := by
  have hs : Set.range (fun p : X × V => kernelFeature K p.1 p.2) =
      {RKHS.kerFun (KernelSpace K) x v | (x) (v)} := by
    ext z
    constructor
    · rintro ⟨⟨x, v⟩, rfl⟩
      exact ⟨x, v, rfl⟩
    · rintro ⟨x, v, rfl⟩
      exact ⟨(x, v), rfl⟩
  rw [hs]
  exact RKHS.kerFun_dense (KernelSpace K)

omit [Fact K.PosSemidef] in
/-- Operator-kernel positivity is equivalent to Hermitian symmetry and the
finitely supported vector quadratic inequalities. -/
lemma positiveKernel_iff_vector_quadratic :
    K.PosSemidef ↔ K.IsHermitian ∧ ∀ a : X →₀ V,
      0 ≤ RCLike.re (a.sum fun x v => a.sum fun y w => inner 𝕜 (K y x v) w) :=
  (RKHS.posSemidef_tfae (K := K)).out 0 2

end

end UnitaryDilation
