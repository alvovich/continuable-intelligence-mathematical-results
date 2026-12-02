import DoubleTreeMinors.LongestMarked
import DoubleTreeMinors.TreeSpine
import Mathlib.Data.Fin.VecNotation

/-! # A spine with no large offshoot, or an actual three-way witness -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors.TreeBags

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
variable {G : SimpleGraph V} {T : SimpleGraph I} (D : TreeBags G T)

/-- The original private side contains a witness of the required depth. -/
def High (h : ℕ) (q z : I) : Prop :=
  ∃ R : Finset V, R ⊆ D.privateHost z q ∧ ForkWitness G h R

theorem private_mono {q z r t : I} (e : T.Adj r t)
    (nested : halfIndices T z q ⊆ halfIndices T t r) :
    D.privateHost z q ⊆ D.privateHost t r := by
  intro v hv
  obtain ⟨i, hi⟩ := D.covers v
  refine mem_sdiff.mpr ⟨D.mem_halfHost.mpr ⟨i, nested (D.private_occurrence hv hi), hi⟩, ?_⟩
  intro opposite
  obtain ⟨j, hj, hbag⟩ := D.mem_halfHost.mp opposite
  exact Finset.disjoint_left.mp (D.half_disjoint e.symm)
    (nested (D.private_occurrence hv hbag)) hj

private theorem private_inside_half {q z r t : I}
    (nested : halfIndices T z q ⊆ halfIndices T t r) :
    D.privateHost z q ⊆ D.halfHost t r := by
  intro v hv
  obtain ⟨i, hi, hbag⟩ := D.mem_halfHost.mp (mem_sdiff.mp hv).1
  exact D.mem_halfHost.mpr ⟨i, nested hi, hbag⟩

/-- Three distinct marked directions at one bag give the next witness depth. -/
theorem fork_of_three_directions {h : ℕ} (conn : RegionConnected G (univ : Finset V))
    (sides : ∀ q z, T.Adj q z → (G.induce (D.halfHost q z : Set V)).Connected)
    {q : I} (n : Fin 3 → I) (ne : Function.Injective n)
    (ed : ∀ i, T.Adj q (n i)) (high : ∀ i, D.High h q (n i)) :
    ForkWitness G (h + 1) univ := by
  choose R inside witness using high
  refine .split conn R (fun _ => subset_univ _) (fun i j ij => ?_) witness ?_
  · exact ((D.private_anticomplete (D.branches_disjoint (ed i) (ed j) (ne.ne ij))).1).mono
      (inside i) (inside j)
  · intro i j k _ ik jk
    obtain ⟨u, hu⟩ := (witness i).connected.1
    obtain ⟨v, hv⟩ := (witness j).connected.1
    have ci := D.private_inside_half (D.branch_subset_opposite (ed k) (ed i) (ne.ne ik))
    have cj := D.private_inside_half (D.branch_subset_opposite (ed k) (ed j) (ne.ne jk))
    have p := (RegionConnected.from_induce (sides q (n k) (ed k))).2 u (ci (inside i hu))
      v (cj (inside j hv))
    refine ⟨u, hu, v, hv, p.mono (fun w hw => mem_sdiff.mpr ⟨mem_univ _, fun wh => ?_⟩)⟩
    exact (mem_sdiff.mp (inside k wh)).2 hw

private theorem exists_sink {h : ℕ} (no : ∀ q z, T.Adj q z → D.High h q z → ¬ D.High h z q) :
    ∃ q, ∀ z, T.Adj q z → ¬ D.High h q z := by
  obtain ⟨x⟩ := D.is_tree.connected.nonempty
  obtain ⟨a, b, p, simple, mark, longest⟩ := Marked.exists_longest (T := T)
    ⟨x, x, Walk.nil, by simp, Marked.nil (D.High h) x⟩
  refine ⟨b, fun z edge hz => ?_⟩
  by_cases inside : z ∈ p.support
  · have pred := D.is_tree.isAcyclic.eq_penultimate_of_adj_end simple edge inside
    have positive : 0 < p.length := by
      by_contra! hn
      have only : p.getVert (p.length - 1) = b := p.getVert_of_length_le (by omega)
      exact edge.ne (pred.trans only).symm
    have atEnd := mark.getVert (i := p.length - 1) (by omega)
    have last : p.length - 1 + 1 = p.length := by omega
    rw [last, p.getVert_length] at atEnd
    exact no b z edge hz (pred.symm ▸ atEnd)
  · have impossible := longest a z (p.concat edge) (simple.concat inside edge) (mark.concat edge hz)
    simp at impossible

private theorem longest_double_marked {h : ℕ} (has :
    ∃ q z, T.Adj q z ∧ D.High h q z ∧ D.High h z q) :
    ∃ a b : I, ∃ p : T.Walk a b, p.IsPath ∧ Marked (fun q z => D.High h q z ∧ D.High h z q) p ∧
      0 < p.length ∧ ∀ a' b' : I, ∀ p' : T.Walk a' b', p'.IsPath →
        Marked (fun q z => D.High h q z ∧ D.High h z q) p' → p'.length ≤ p.length := by
  obtain ⟨q, z, e, forward, reverse⟩ := has
  have first : Marked (fun s t => D.High h s t ∧ D.High h t s) e.toWalk := by
    simpa [Adj.toWalk, Marked] using And.intro forward reverse
  obtain ⟨a, b, p, simple, mark, long⟩ := Marked.exists_longest ⟨q, z, e.toWalk, .of_adj e, first⟩
  have pos := long q z e.toWalk (.of_adj e) first
  have one : 1 ≤ p.length := by simpa using pos
  exact ⟨a, b, p, simple, mark, one, long⟩

set_option maxHeartbeats 1000000 in
-- Indexing and ordering the interior three directions requires extra typeclass reduction.
open scoped Classical in
/-- The actual spine and its marked offshoot dichotomy. -/
theorem spine_or_larger_witness {h : ℕ} (conn : RegionConnected G (univ : Finset V))
    (sides : ∀ q z, T.Adj q z → (G.induce (D.halfHost q z : Set V)).Connected) :
    (∃ a b : I, ∃ p : T.Walk a b, p.IsPath ∧
      ∀ q ∈ p.support.toFinset, ∀ z ∈ offshoots (T := T) p.support.toFinset q,
        ¬ D.High h q z) ∨ ForkWitness G (h + 1) univ := by
  classical
  by_cases found : ForkWitness G (h + 1) univ
  · exact Or.inr found
  apply Or.inl
  by_cases both : ∃ q z, T.Adj q z ∧ D.High h q z ∧ D.High h z q
  · obtain ⟨a, b, p, simple, marks, pos, max⟩ := D.longest_double_marked both
    refine ⟨a, b, p, simple, ?_⟩
    intro q hq z hz high
    obtain ⟨edge, absent⟩ := (mem_offshoots _ _ _).mp hz
    have outside : z ∉ p.support := fun h => absent (List.mem_toFinset.mpr h)
    obtain ⟨i, hi, bound⟩ := mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hq)
    have markedBack {r : I} (adj : T.Adj q r) (rmem : r ∈ p.support) (hm : D.High h q r) :
        D.High h z q := by
      obtain ⟨R, sub, w⟩ := hm
      have ne : r ≠ z := fun eq => outside (eq ▸ rmem)
      exact ⟨R, sub.trans (D.private_mono edge.symm (D.branch_subset_opposite edge adj ne)), w⟩
    have edgeForward (lt : i < p.length) :
        T.Adj q (p.getVert (i + 1)) ∧ D.High h q (p.getVert (i + 1)) := by
      rw [← hi]
      exact ⟨p.adj_getVert_succ lt, (marks.getVert lt).1⟩
    have edgeBack (nz : i ≠ 0) :
        T.Adj q (p.getVert (i - 1)) ∧ D.High h q (p.getVert (i - 1)) := by
      have lt : i - 1 < p.length := by omega
      have eq : i - 1 + 1 = i := by omega
      have adj := (p.adj_getVert_succ lt).symm
      have mark := (marks.getVert lt).2
      rw [eq, hi] at adj mark
      exact ⟨adj, mark⟩
    by_cases h0 : i = 0
    · have e := edgeForward (by omega)
      have eq : q = a := hi.symm.trans (by simp [h0])
      have reverse := markedBack e.1 (p.getVert_mem_support _) e.2
      have e' : T.Adj z a := eq ▸ edge.symm
      have pair : D.High h z a ∧ D.High h a z := eq ▸ ⟨reverse, high⟩
      have gone := max z b (p.cons e') ((cons_isPath_iff _ _).mpr ⟨simple, outside⟩)
        (marks.cons e' pair)
      simp at gone
    by_cases hn : i = p.length
    · have e := edgeBack h0
      have eq : q = b := hi.symm.trans (by simp [hn])
      have reverse := markedBack e.1 (p.getVert_mem_support _) e.2
      have e' : T.Adj b z := eq ▸ edge
      have pair : D.High h b z ∧ D.High h z b := eq ▸ ⟨high, reverse⟩
      have gone := max a z (p.concat e') (simple.concat outside e') (marks.concat e' pair)
      simp at gone
    have le := edgeBack h0
    have ri := edgeForward (by omega)
    let n : Fin 3 → I := ![p.getVert (i - 1), p.getVert (i + 1), z]
    have distinct : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
      intro same
      have lhs : i - 1 ≤ p.length := by omega
      have rhs : i + 1 ≤ p.length := by omega
      have eq := simple.getVert_injOn lhs rhs same
      omega
    have different (s : ℕ) : p.getVert s ≠ z := fun same => outside (same ▸ p.getVert_mem_support s)
    have inj : Function.Injective n := by
      intro s t eq
      fin_cases s <;> fin_cases t <;>
        first
        | rfl
        | exact (distinct eq).elim
        | exact (distinct eq.symm).elim
        | exact (different _ eq).elim
        | exact (different _ eq.symm).elim
    apply found (D.fork_of_three_directions conn sides (q := q) n inj ?_ ?_)
    · intro s
      fin_cases s
      · exact le.1
      · exact ri.1
      · exact edge
    · intro s
      fin_cases s
      · exact le.2
      · exact ri.2
      · exact high
  · obtain ⟨q, sink⟩ := D.exists_sink (fun q z edge qz zq => both ⟨q, z, edge, qz, zq⟩)
    refine ⟨q, q, Walk.nil, by simp, ?_⟩
    intro r hr z hz
    have eq : r = q := by simpa using hr
    subst r
    exact sink z ((mem_offshoots _ _ _).mp hz).1

end DoubleTreeMinors.TreeBags
