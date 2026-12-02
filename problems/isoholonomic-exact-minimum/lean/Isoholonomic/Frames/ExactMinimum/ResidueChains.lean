import Isoholonomic.Frames.ExactMinimum.SpectralChain

/-!
# Residue chains for a weak interlacing pair

A compression coordinate of index `j` lies between full coordinates `j` and
`j+s`. Division by `s` enumerates the chains and their positions.
-/

namespace Isoholonomic.ResidueChains

open scoped BigOperators

/-- Number of compression coordinates in the residue class of `r`. -/
def chainLength (m : ℕ) {s : ℕ} (r : Fin s) : ℕ :=
  (m + (s - 1 - (r : ℕ))) / s

theorem lt_chainLength_iff (m : ℕ) {s : ℕ} (r : Fin s) (k : ℕ) :
    k < chainLength m r ↔ (r : ℕ) + k * s < m := by
  have hs := Nat.zero_lt_of_lt r.isLt
  rw [Nat.lt_iff_add_one_le, chainLength, Nat.le_div_iff_mul_le hs, Nat.add_mul, one_mul]
  have hr := r.isLt
  omega

/-- The compression coordinate belonging to residue `r` at position `k`. -/
def compressionIndex {m s : ℕ} (r : Fin s) (k : Fin (chainLength m r)) : Fin m :=
  ⟨(r : ℕ) + (k : ℕ) * s, (lt_chainLength_iff m r k).mp k.isLt⟩

@[simp] theorem compressionIndex_val {m s : ℕ} (r : Fin s) (k : Fin (chainLength m r)) :
    (compressionIndex r k : ℕ) = (r : ℕ) + (k : ℕ) * s := rfl

/-- Residue and quotient give a bijection with all compression coordinates. -/
def compressionEquiv (m s : ℕ) (hs : 0 < s) :
    (Σ r : Fin s, Fin (chainLength m r)) ≃ Fin m where
  toFun p := compressionIndex p.1 p.2
  invFun j :=
    let r : Fin s := ⟨(j : ℕ) % s, Nat.mod_lt _ hs⟩
    ⟨r, ⟨(j : ℕ) / s, (lt_chainLength_iff m r ((j : ℕ) / s)).mpr (by
      simpa only [r, Nat.mul_comm] using (Nat.mod_add_div (j : ℕ) s).trans_lt j.isLt)⟩⟩
  left_inv := by
    rintro ⟨r, k⟩
    have hmod : ((r : ℕ) + (k : ℕ) * s) % s = (r : ℕ) := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    have hdiv : ((r : ℕ) + (k : ℕ) * s) / s = (k : ℕ) := by
      rw [Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt r.isLt, zero_add]
    have hr : (⟨((r : ℕ) + (k : ℕ) * s) % s, Nat.mod_lt _ hs⟩ : Fin s) = r :=
      Fin.ext hmod
    exact Sigma.ext hr ((Fin.heq_ext_iff (congrArg (chainLength m) hr)).2 hdiv)
  right_inv := by
    intro j
    apply Fin.ext
    change (j : ℕ) % s + (j : ℕ) / s * s = (j : ℕ)
    rw [Nat.mul_comm, Nat.mod_add_div]

/-- Full chain coordinate before a compression coordinate. -/
def leftIndex {m s : ℕ} (j : Fin m) : Fin (m + s) := j.castAdd s

/-- Full chain coordinate after a compression coordinate. -/
def rightIndex {m s : ℕ} (j : Fin m) : Fin (m + s) :=
  ⟨(j : ℕ) + s, Nat.add_lt_add_right j.isLt s⟩

/-- First full coordinate of the chain with residue `r`. -/
def startIndex (m : ℕ) {s : ℕ} (r : Fin s) : Fin (m + s) :=
  ⟨(r : ℕ), by have := r.isLt; omega⟩

/-- The starting full coordinates and the successors of all compression coordinates
are a bijection with all full coordinates. -/
def fullEquiv (m s : ℕ) : Fin s ⊕ Fin m ≃ Fin (m + s) where
  toFun := Sum.elim (startIndex m) rightIndex
  invFun j := if h : (j : ℕ) < s then Sum.inl ⟨j, h⟩
    else Sum.inr ⟨(j : ℕ) - s, by have := j.isLt; omega⟩
  left_inv := by
    intro j
    cases j with
    | inl r => simp [startIndex, r.isLt]
    | inr j =>
        have h : ¬(j : ℕ) + s < s := by omega
        simp [rightIndex, h]
  right_inv := by
    intro j
    dsimp only
    split
    · rfl
    · apply Fin.ext
      change (j : ℕ) - s + s = (j : ℕ)
      omega

/-- Coverage of the compression coordinates, as a sum identity. -/
theorem sum_compression {M : Type*} [AddCommMonoid M] {m s : ℕ}
    (hs : 0 < s) (f : Fin m → M) :
    (∑ r : Fin s, ∑ k : Fin (chainLength m r), f (compressionIndex r k)) = ∑ j, f j := by
  rw [← Fintype.sum_sigma']
  exact (compressionEquiv m s hs).sum_comp f

/-- Coverage of the full coordinates, as a sum identity. -/
theorem sum_full {M : Type*} [AddCommMonoid M] {m s : ℕ} (f : Fin (m + s) → M) :
    (∑ r : Fin s, f (startIndex m r)) + (∑ j : Fin m, f (rightIndex j)) = ∑ j, f j := by
  have h := (fullEquiv m s).sum_comp f
  rw [Fintype.sum_sum_type] at h
  exact h

/-- Adding one full stride adds one coordinate to every residue class. -/
theorem chainLength_add_stride (m : ℕ) {s : ℕ} (r : Fin s) :
    chainLength (m + s) r = chainLength m r + 1 := by
  have hs := Nat.zero_lt_of_lt r.isLt
  unfold chainLength
  rw [show m + s + (s - 1 - (r : ℕ)) = (m + (s - 1 - (r : ℕ))) + s by omega,
    Nat.add_div_right _ hs]

/-- The full coordinate at a position in its chain. -/
def fullIndex {m s : ℕ} (r : Fin s) (k : Fin (chainLength m r + 1)) : Fin (m + s) :=
  compressionIndex r (k.cast (chainLength_add_stride m r).symm)

@[simp] theorem fullIndex_zero {m s : ℕ} (r : Fin s) :
    fullIndex (m := m) r 0 = startIndex m r := by
  apply Fin.ext
  simp [fullIndex, startIndex]

theorem fullIndex_castSucc {m s : ℕ} (r : Fin s) (k : Fin (chainLength m r)) :
    fullIndex r k.castSucc = leftIndex (compressionIndex r k) := by
  apply Fin.ext
  simp [fullIndex, leftIndex]

theorem fullIndex_succ {m s : ℕ} (r : Fin s) (k : Fin (chainLength m r)) :
    fullIndex r k.succ = rightIndex (compressionIndex r k) := by
  apply Fin.ext
  simp [fullIndex, rightIndex, Nat.succ_mul, Nat.add_assoc]

/-- The ordered list of compression coordinates and their full successors in one chain. -/
def chainPoints {m s : ℕ} (x : Fin (m + s) → ℝ) (y : Fin m → ℝ)
    (r : Fin s) : List (ℝ × ℝ) :=
  List.ofFn fun k : Fin (chainLength m r) =>
    (y (compressionIndex r k), x (rightIndex (compressionIndex r k)))

/-- The phases in the same order as the compression coordinates of a chain. -/
def chainPhases {m s : ℕ} (q : Fin m → ℝ) (r : Fin s) : List ℝ :=
  List.ofFn fun k : Fin (chainLength m r) => q (compressionIndex r k)

/-- A residue list preserves the order of its original compression coordinates. -/
theorem compressionIndex_strictMono {m s : ℕ} (r : Fin s) :
    StrictMono (compressionIndex (m := m) r) := by
  intro i j hij
  change (r : ℕ) + (i : ℕ) * s < (r : ℕ) + (j : ℕ) * s
  exact Nat.add_lt_add_left
    (Nat.mul_lt_mul_of_pos_right hij (Nat.zero_lt_of_lt r.isLt)) _

/-- Each phase occurs in exactly one chain at the same position as its compression entry. -/
theorem sum_chainPhases {M : Type*} [AddCommMonoid M] {m s : ℕ}
    (hs : 0 < s) (q : Fin m → ℝ) (f : ℝ → M) :
    (∑ r : Fin s, ((chainPhases q r).map f).sum) = ∑ j, f (q j) := by
  simp only [chainPhases, ← List.ofFn_comp', List.sum_ofFn]
  exact sum_compression hs (fun j => f (q j))

/-- Weak interlacing along a finite chain yields the recursive spectral data interface. -/
private theorem spectralData_ofFn (l : ℕ) (x : Fin (l + 1) → ℤ)
    (y q : Fin l → ℝ)
    (hleft : ∀ k, (x k.castSucc : ℝ) ≤ y k)
    (hright : ∀ k, y k ≤ (x k.succ : ℝ))
    (hq : ∀ k, 0 ≤ q k ∧ q k < 1 ∧ ∃ z : ℤ, y k = (z : ℝ) + q k) :
    SpectralChain.SpectralData (x 0) (List.ofFn q)
      (List.ofFn fun k => (y k, (x k.succ : ℝ))) := by
  induction l with
  | zero => simp [SpectralChain.SpectralData]
  | succ l ih =>
      rw [List.ofFn_succ, List.ofFn_succ]
      change 0 ≤ q 0 ∧ q 0 < 1 ∧ (x 0 : ℝ) ≤ y 0 ∧ y 0 ≤ (x (0 : Fin (l+1)).succ : ℝ) ∧
        ∃ z w : ℤ, y 0 = (z : ℝ) + q 0 ∧ (x (0 : Fin (l+1)).succ : ℝ) = (w : ℝ) ∧
          SpectralChain.SpectralData w (List.ofFn fun k : Fin l => q k.succ)
            (List.ofFn fun k : Fin l => (y k.succ, (x k.succ.succ : ℝ)))
      obtain ⟨hq0, hq1, z, hz⟩ := hq 0
      exact ⟨hq0, hq1, hleft 0, hright 0, z, x (0 : Fin (l+1)).succ, hz, rfl,
        ih (fun k => x k.succ) (fun k => y k.succ) (fun k => q k.succ)
          (fun k => hleft k.succ) (fun k => hright k.succ) (fun k => hq k.succ)⟩

/-- Residue lists inherit weak interlacing and phase congruences from the full arrays. -/
theorem spectralData_of_interlacing {m s : ℕ} (x : Fin (m + s) → ℤ)
    (y q : Fin m → ℝ)
    (hleft : ∀ j, (x (leftIndex (s := s) j) : ℝ) ≤ y j)
    (hright : ∀ j, y j ≤ (x (rightIndex (s := s) j) : ℝ))
    (hq : ∀ j, 0 ≤ q j ∧ q j < 1 ∧ ∃ z : ℤ, y j = (z : ℝ) + q j)
    (r : Fin s) :
    SpectralChain.SpectralData (x (startIndex m r)) (chainPhases q r)
      (chainPoints (fun j => (x j : ℝ)) y r) := by
  have h := spectralData_ofFn (chainLength m r) (fun k => x (fullIndex r k))
    (fun k => y (compressionIndex r k)) (fun k => q (compressionIndex r k))
    (fun k => by simpa only [fullIndex_castSucc] using hleft (compressionIndex r k))
    (fun k => by simpa only [fullIndex_succ] using hright (compressionIndex r k))
    (fun k => hq (compressionIndex r k))
  simpa only [fullIndex_zero, fullIndex_succ, chainPoints, chainPhases] using h

/-- The compression entries in all residue chains cover the compression list with multiplicity. -/
theorem sum_compression_points {M : Type*} [AddCommMonoid M] {m s : ℕ}
    (hs : 0 < s) (x : Fin (m + s) → ℝ) (y : Fin m → ℝ) (f : ℝ → M) :
    (∑ r : Fin s, (((chainPoints x y r).map Prod.fst).map f).sum) = ∑ j, f (y j) := by
  simp only [chainPoints, ← List.ofFn_comp', List.sum_ofFn]
  exact sum_compression hs (fun j => f (y j))

/-- Each full coordinate occurs once, as the start of a chain or the successor of a
compression entry in that chain. -/
theorem sum_full_points {M : Type*} [AddCommMonoid M] {m s : ℕ}
    (hs : 0 < s) (x : Fin (m + s) → ℝ) (y : Fin m → ℝ) (f : ℝ → M) :
    (∑ r : Fin s, (((x (startIndex m r)) :: (chainPoints x y r).map Prod.snd).map f).sum) =
      ∑ j, f (x j) := by
  simp only [chainPoints, List.map_cons, List.sum_cons, ← List.ofFn_comp', List.sum_ofFn,
    Finset.sum_add_distrib]
  rw [sum_compression hs (fun j => f (x (rightIndex j)))]
  exact sum_full (fun j => f (x j))

/-- The interlacing arrays and phase congruences imply the sector trace-square lower bound
without an additional assumption about how the chains are extracted. -/
theorem trace_cost_bound_of_interlacing {m s : ℕ} (hs : 0 < s)
    (x : Fin (m + s) → ℤ) (y q : Fin m → ℝ) (bottom : ℝ)
    (hleft : ∀ j, (x (leftIndex (s := s) j) : ℝ) ≤ y j)
    (hright : ∀ j, y j ≤ (x (rightIndex (s := s) j) : ℝ))
    (hq : ∀ j, 0 ≤ q j ∧ q j < 1 ∧ ∃ z : ℤ, y j = (z : ℝ) + q j)
    (htrace : (∑ j, (x j : ℝ)) - (∑ j, y j) = (s : ℝ) * bottom) :
    2 * (∑ r : Fin s, SpectralChain.symmetricPhaseCost (chainPhases q r)) ≤
      (∑ j, (x j : ℝ) ^ 2) - (∑ j, y j ^ 2) - (s : ℝ) * bottom ^ 2 := by
  let X (j : Fin (m + s)) : ℝ := x j
  let P (r : Fin s) := chainPoints X y r
  have hX (f : ℝ → ℝ) :
      (∑ r : Fin s, ((X (startIndex m r) :: (P r).map Prod.snd).map f).sum) =
        ∑ j, f (X j) :=
    sum_full_points hs X y f
  have hY (f : ℝ → ℝ) : (∑ r : Fin s, (((P r).map Prod.fst).map f).sum) =
      ∑ j, f (y j) :=
    sum_compression_points hs X y f
  have htrace' :
      (∑ r : Fin s, ((X (startIndex m r) :: (P r).map Prod.snd).sum -
        ((P r).map Prod.fst).sum)) = (Fintype.card (Fin s) : ℝ) * bottom := by
    rw [Finset.sum_sub_distrib]
    have hx := hX id
    have hy := hY id
    simp only [List.map_id, id_eq] at hx hy
    rw [hx, hy, Fintype.card_fin]
    exact htrace
  have h := SpectralChain.sum_symmetricPhaseCost_le_of_spectral_data
    (fun r : Fin s => x (startIndex m r)) P (chainPhases q) bottom
    (fun r => spectralData_of_interlacing x y q hleft hright hq r) htrace'
  rw [Finset.sum_sub_distrib, hX (fun a => a ^ 2), hY (fun a => a ^ 2),
    Fintype.card_fin] at h
  exact h

#print axioms compressionEquiv
#print axioms fullEquiv
#print axioms sum_compression
#print axioms sum_full
#print axioms spectralData_of_interlacing
#print axioms sum_compression_points
#print axioms sum_full_points
#print axioms sum_chainPhases
#print axioms trace_cost_bound_of_interlacing

end Isoholonomic.ResidueChains
