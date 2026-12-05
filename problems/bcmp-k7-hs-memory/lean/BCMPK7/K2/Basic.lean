import BCMPK7.K2.Plays

/-!
# General facts on plays, memory, eventual maxima and Borel sets

The lemmas `hist_succ`, `endPos_hist_succ`, `src_eq_endPos`, `memory_hist_succ`,
`isBorelBranchSet_cylinder` and `isBorelBranchSet_infOften` are copies of the same lemmas of the
sanity file of the common games module (same authors), in the namespace `BCMPK2`.
-/

set_option autoImplicit false

namespace BCMPK2

open BCMP Filter

/-- A value seen infinitely often recurs after every time. -/
theorem InfOften.exists_ge {α : Type} {f : ℕ → α} {a : α} (h : InfOften f a) (N : ℕ) :
    ∃ n, N ≤ n ∧ f n = a := by
  obtain ⟨n, hn, hN⟩ := h.exists_gt N
  exact ⟨n, le_of_lt hN, hn⟩

/-- A value that recurs after every time is seen infinitely often. -/
theorem infOften_of_forall_exists {α : Type} {f : ℕ → α} {a : α}
    (h : ∀ N, ∃ n, N ≤ n ∧ f n = a) : InfOften f a := by
  refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
  obtain ⟨n, hn, hfn⟩ := h (B + 1)
  have := hB hfn
  omega

/-- If `a` is the maximal value seen infinitely often, then from some time on every value is at
most `a`. -/
theorem IsMaxInfOften.eventually_le {α : Type} [Finite α] [LinearOrder α] {f : ℕ → α} {a : α}
    (h : IsMaxInfOften f a) : ∃ N, ∀ n, N ≤ n → f n ≤ a := by
  have hfin : {n | a < f n}.Finite := by
    have : {n | a < f n} = ⋃ b ∈ {b | a < b}, {n | f n = b} := by
      ext n; simp
    rw [this]
    refine Set.Finite.biUnion (Set.toFinite _) fun b hb => ?_
    by_contra hinf
    exact absurd (h.2 b hinf) (not_le.mpr hb)
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨B + 1, fun n hn => ?_⟩
  by_contra hlt
  have := hB (show n ∈ {n | a < f n} from not_le.mp hlt)
  omega

section Plays

variable {D Q Λ : Type} (A : Arena D Q Λ)

theorem hist_succ (π : ℕ → A.Edge) (n : ℕ) : A.hist π (n + 1) = A.hist π n ++ [π n] := by
  simp [Arena.hist, List.range_succ]

theorem endPos_hist_succ (π : ℕ → A.Edge) (n : ℕ) :
    A.endPos (A.hist π (n + 1)) = (π n).target := by
  simp [Arena.endPos, hist_succ]

/-- Along a play, edge `n` starts where the history of length `n` ends. -/
theorem src_eq_endPos {A : Arena D Q Λ} {π : ℕ → A.Edge} (hπ : A.IsPlay π) :
    ∀ n, (π n).src = A.endPos (A.hist π n)
  | 0 => by simpa [Arena.endPos, Arena.hist] using hπ.1
  | n + 1 => by rw [hπ.2 n, endPos_hist_succ]

/-- The memory along a play: `m_0 = m0` and `m_{n+1} = δ(m_n, π n)`. -/
theorem memory_hist_succ {pl : Player} {M : Type} (S : MemStrategy A pl M)
    (π : ℕ → A.Edge) (n : ℕ) :
    S.memory (A.hist π (n + 1)) = S.update (S.memory (A.hist π n)) (π n) := by
  simp [MemStrategy.memory, hist_succ]

end Plays

/-! ## Borel sets of branches -/

/-- A cylinder `{b | b n = d}` is Borel. -/
theorem isBorelBranchSet_cylinder {D : Type} (n : ℕ) (d : D) :
    IsBorelBranchSet {b : Branch D | b n = d} := by
  apply MeasurableSpace.measurableSet_generateFrom
  change @IsOpen (Branch D) (branchTopology D) ((fun b : Branch D => b n) ⁻¹' {d})
  have hd : @IsOpen D ⊥ {d} := @isOpen_discrete D ⊥ (@DiscreteTopology.mk D ⊥ rfl) {d}
  exact @IsOpen.preimage _ _ (branchTopology D) ⊥ (fun b => b n)
    (@continuous_apply ℕ (fun _ => D) (fun _ => ⊥) n) {d} hd

/-- The set of branches in which `d` occurs infinitely often is Borel (a `G_δ` set). -/
theorem isBorelBranchSet_infOften {D : Type} (d : D) :
    IsBorelBranchSet {b : Branch D | InfOften b d} := by
  have : {b : Branch D | InfOften b d} = ⋂ a : ℕ, ⋃ m : ℕ, ⋃ (_ : a ≤ m), {b | b m = d} := by
    ext b
    simp [InfOften, ← Nat.frequently_atTop_iff_infinite, Filter.frequently_atTop]
  rw [this]
  exact MeasurableSet.iInter fun a => MeasurableSet.iUnion fun m =>
    MeasurableSet.iUnion fun _ => isBorelBranchSet_cylinder m d

end BCMPK2
