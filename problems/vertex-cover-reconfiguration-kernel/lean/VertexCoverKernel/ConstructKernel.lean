import VertexCoverKernel.ConstructCrown

/-! # Executable construction of the common addition-removal and jumping kernel -/

namespace VertexCoverKernel

open Finset ResidualFlow

variable {V : Type*} [LinearOrder V] [Fintype V]

omit [LinearOrder V] in
theorem matchingNetwork_point_count : Fintype.card (Point V) = 4 * (Fintype.card V + 1) := by
  rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin]
  change 4 * Fintype.card (Option V) = _
  rw [Fintype.card_option]

/-- The retained set and cardinality shift are determined by the actual search. -/
def constructKernel (G : SimpleGraph V) [DecidableRel G.Adj] (V₀ S T : Finset V) :
    Finset V × ℕ :=
  let WH := computedCrown G V₀ S T
  (remainder V₀ WH.1 WH.2, WH.2.card)

/-- One computed kernel preserves both distances in the original graph. -/
theorem constructKernel_correct (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₀ S T : Finset V) (hS : CoverOn G V₀ S) (hT : CoverOn G V₀ T) :
    let K := constructKernel G V₀ S T
    let R := K.1
    let h := K.2
    R ⊆ V₀ ∧
      CoverOn G R (S ∩ R) ∧ CoverOn G R (T ∩ R) ∧
      (S ∩ R).card + h = S.card ∧ (T ∩ R).card + h = T.card ∧
      R.card ≤ (S ∩ R).card + (T ∩ R).card ∧
      (∀ K n, max S.card T.card ≤ K →
        (Within (CapCover G V₀ K) TAR n S T ↔
          Within (CapCover G R (K - h)) TAR n (S ∩ R) (T ∩ R))) ∧
      (∀ k n, S.card = k → T.card = k →
        (Within (FixedCover G V₀ k) TJ n S T ↔
          Within (FixedCover G R (k - h)) TJ n (S ∩ R) (T ∩ R))) := by
  let WH := computedCrown G V₀ S T
  obtain ⟨c⟩ := computedCrown_correct hS hT
  obtain ⟨hR, hS', hT', hSC, hTC, hSmall, hTar, hTj⟩ := c.joint_kernel hS hT
  refine ⟨hR, hS', hT', hSC, hTC, hSmall, fun K n hK => ?_, hTj⟩
  have hh : WH.2.card ≤ S.card := card_le_card c.head_subset_left
  exact hTar K n (hh.trans ((le_max_left _ _).trans hK))

/-- The measured number of residual membership tests in each candidate-left search. -/
def residualBodyProbes (U : Finset V) (S P : Finset (Arc V)) : ℕ :=
  ∑ u ∈ U, (measuredReachLayer (residualEdge arcTail arcHead S P)
    (left u) (Fintype.card (Point V))).1

theorem residualBodyProbes_bound (U : Finset V) (S P : Finset (Arc V)) :
    residualBodyProbes U S P ≤ U.card * Fintype.card (Point V) ^ 3 := by
  unfold residualBodyProbes
  apply (sum_le_sum fun u _ => measuredReachLayer_probes
    (residualEdge arcTail arcHead S P) (left u) (Fintype.card (Point V))).trans
  simp [pow_succ, Nat.mul_assoc]

/-- A charge for the actual executed augmentation and body searches plus simple scans. -/
def kernelWork (G : SimpleGraph V) [DecidableRel G.Adj] (V₀ S T : Finset V) : ℕ :=
  let U := V₀ \ (S ∪ T)
  let D := S ∩ T
  let C := canonicalBoundary G U D
  let result := maximumFlow arcTail arcHead C source sink
  let v := Fintype.card (Point V)
  result.calls * cutRoundVisitBound v C.card +
    residualBodyProbes U C result.selected * (C.card + 1) + U.card * D.card

/-- The counts of the actual finite construction are bounded in the original sizes. -/
theorem kernelWork_poly (G : SimpleGraph V) [DecidableRel G.Adj] (V₀ S T : Finset V) :
    let n := Fintype.card V
    let v := Fintype.card (Point V)
    let a := 2 * n + n ^ 2
    kernelWork G V₀ S T ≤
      (a + 1) * cutRoundVisitBound v a + n * v ^ 3 * (a + 1) + n ^ 2 := by
  intro n v a
  let U := V₀ \ (S ∪ T)
  let D := S ∩ T
  let C := canonicalBoundary G U D
  let result := maximumFlow arcTail arcHead C source sink
  have hU : U.card ≤ n := card_le_univ U
  have hD : D.card ≤ n := card_le_univ D
  have hC : C.card ≤ a := by
    have h := boundary_card_le G U D
    dsimp only [a]
    rw [pow_two, two_mul]
    exact h.trans (add_le_add (add_le_add hU hD) (Nat.mul_le_mul hU hD))
  have hres := maximumFlow_spec arcTail arcHead C (@source_ne_sink V)
  have hcall : result.calls ≤ a + 1 := hres.2.1.trans (Nat.add_le_add_right hC _)
  have hVisits := residualBodyProbes_bound U C result.selected
  have hBr : residualBodyProbes U C result.selected ≤ n * v ^ 3 :=
    hVisits.trans (Nat.mul_le_mul_right _ hU)
  have hVisit : cutRoundVisitBound v C.card ≤ cutRoundVisitBound v a :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right hC _)
  change result.calls * cutRoundVisitBound v C.card +
    residualBodyProbes U C result.selected * (C.card + 1) + U.card * D.card ≤ _
  exact add_le_add (add_le_add (Nat.mul_le_mul hcall hVisit)
    (Nat.mul_le_mul hBr (Nat.add_le_add_right hC _))) (by rw [pow_two]; exact Nat.mul_le_mul hU hD)

end VertexCoverKernel
