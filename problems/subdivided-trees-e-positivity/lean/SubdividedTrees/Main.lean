import SubdividedTrees.Coded

/-!
# The theorem

Every rooted tree has a coded form, and e-positivity does not depend on the names of the vertices.
-/

set_option autoImplicit false

namespace SubdividedTrees

open Finset

/-- The chromatic symmetric polynomials of isomorphic graphs agree. -/
theorem chromatic_congr {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : V ≃ W) (h : ∀ u v, G.Adj u v ↔ H.Adj (φ u) (φ v)) (N : ℕ) :
    chromatic G N = chromatic H N := by
  classical
  refine Finset.sum_equiv (Equiv.arrowCongr φ (Equiv.refl _)) (fun κ => ?_) fun κ _ => ?_
  · simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hκ u v huv
      have := hκ (φ.symm u) (φ.symm v) ((h _ _).2 (by simpa using huv))
      simpa using this
    · intro hκ u v huv
      have := hκ (φ u) (φ v) ((h _ _).1 huv)
      simpa using this
  · refine Fintype.prod_equiv φ _ _ fun v => ?_
    simp

/-- e-positivity is invariant under isomorphisms. -/
theorem isEPositive_congr {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : V ≃ W) (h : ∀ u v, G.Adj u v ↔ H.Adj (φ u) (φ v)) :
    IsEPositive G ↔ IsEPositive H := by
  have hc : Fintype.card V = Fintype.card W := Fintype.card_congr φ
  unfold IsEPositive
  rw [chromatic_congr φ h, hc]

/-- Every finite tree with a root has a coded form. -/
theorem exists_code {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) : ∃ (t : ℕ) (par : ℕ → ℕ) (hpar : ∀ k, par k ≤ k)
      (e : Fin (t + 1) ≃ V) (edge : Fin t ≃ G.edgeSet), Fintype.card V = t + 1 ∧ e 0 = r ∧
      ∀ k : Fin t, (edge k : Sym2 V) =
        s(e k.succ, e ⟨par k, by have := hpar k; omega⟩) := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨r⟩
  obtain ⟨t, hcard⟩ : ∃ t, Fintype.card V = t + 1 := ⟨Fintype.card V - 1, by omega⟩
  obtain ⟨e, hmono⟩ : ∃ e : Fin (t + 1) ≃ V, Monotone fun k => G.dist (e k) r :=
    ⟨(Tuple.sort fun k => G.dist ((Fintype.equivFinOfCardEq hcard).symm k) r).trans
      (Fintype.equivFinOfCardEq hcard).symm,
      Tuple.monotone_sort fun k => G.dist ((Fintype.equivFinOfCardEq hcard).symm k) r⟩
  have he0 : e 0 = r := by
    have h1 : G.dist (e 0) r ≤ G.dist (e (e.symm r)) r := hmono (Fin.zero_le _)
    rw [e.apply_symm_apply, SimpleGraph.dist_self] at h1
    exact hG.connected.dist_eq_zero_iff.1 (Nat.le_zero.1 h1)
  have hparent : ∀ v : V, v ≠ r → ∃ u, G.Adj v u ∧ G.dist u r < G.dist v r := by
    intro v hv
    obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist v r
    cases p with
    | nil => exact absurd rfl hv
    | cons hadj q =>
      refine ⟨_, hadj, ?_⟩
      have h1 := SimpleGraph.dist_le q
      rw [SimpleGraph.Walk.length_cons] at hp
      omega
  have hne : ∀ k : Fin t, e k.succ ≠ r := by
    intro k hk
    rw [← he0] at hk
    exact (Fin.succ_ne_zero k) (e.injective hk)
  choose p hp1 hp2 using fun k : Fin t => hparent (e k.succ) (hne k)
  have hidx : ∀ k : Fin t, (e.symm (p k) : ℕ) ≤ k := by
    intro k
    by_contra hcon
    have h1 : k.succ ≤ e.symm (p k) := by
      rw [Fin.le_iff_val_le_val, Fin.val_succ]
      omega
    have h2 : G.dist (e k.succ) r ≤ G.dist (e (e.symm (p k))) r := hmono h1
    rw [e.apply_symm_apply] at h2
    exact absurd (hp2 k) (not_lt.2 h2)
  have hF : Function.Injective fun k : Fin t =>
      (⟨s(e k.succ, p k), (SimpleGraph.mem_edgeSet _).2 (hp1 k)⟩ : G.edgeSet) := by
    intro k l hkl
    have h1 : s(e k.succ, p k) = s(e l.succ, p l) := congrArg Subtype.val hkl
    rcases Sym2.eq_iff.1 h1 with ⟨h2, _⟩ | ⟨h2, h3⟩
    · exact Fin.succ_injective _ (e.injective h2)
    · have h4 := hp2 k
      have h5 := hp2 l
      rw [h2, h3] at h4
      exact absurd h4 h5.not_gt
  have hcardE : Fintype.card (Fin t) = Fintype.card G.edgeSet := by
    have h1 := hG.card_edgeFinset
    rw [SimpleGraph.edgeFinset_card, hcard] at h1
    rw [Fintype.card_fin]
    omega
  refine ⟨t, fun n => if h : n < t then (e.symm (p ⟨n, h⟩) : ℕ) else 0, fun k => ?_, e,
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨hF, hcardE⟩), hcard, he0,
    fun k => ?_⟩
  · dsimp only
    split_ifs with h
    · exact hidx ⟨k, h⟩
    · exact Nat.zero_le _
  · change s(e k.succ, p k) = _
    refine congrArg (fun x => s(e k.succ, x)) ?_
    rw [← e.apply_symm_apply (p k)]
    congr 1
    exact Fin.ext (by dsimp only; rw [dif_pos k.2])

/-- The renaming of the vertices. -/
def rename {V : Type*} {G : SimpleGraph V} {t : ℕ} (e : Fin (t + 1) ≃ V)
    (edge : Fin t ≃ G.edgeSet) : Code t ≃ Vertex G :=
  Equiv.sumCongr e (Equiv.sumCongr edge (Equiv.refl _))

/-- The renaming is an isomorphism. -/
theorem rename_adj {V : Type*} {G : SimpleGraph V} {t : ℕ} {par : ℕ → ℕ} (hpar : ∀ k, par k ≤ k)
    (e : Fin (t + 1) ≃ V) (edge : Fin t ≃ G.edgeSet) (hedge : ∀ k : Fin t, (edge k : Sym2 V) =
      s(e k.succ, e ⟨par k, by have := hpar k; omega⟩)) (u v : Code t) :
    (coded t par).Adj u v ↔ (subdivided G (e 0)).Adj (rename e edge u) (rename e edge v) := by
  have key : ∀ u v : Code t,
      codeLink t par u v ↔ link G (e 0) (rename e edge u) (rename e edge v) := by
    rintro (w | x) (w' | (k | b))
    · exact Iff.rfl
    · change ((w : ℕ) = k + 1 ∨ (w : ℕ) = par k) ↔ e w ∈ (edge k : Sym2 V)
      rw [hedge, Sym2.mem_iff, e.injective.eq_iff, e.injective.eq_iff, Fin.ext_iff, Fin.ext_iff,
        Fin.val_succ]
    · change (w : ℕ) = 0 ↔ e w = e 0
      rw [e.injective.eq_iff, Fin.ext_iff, Fin.val_zero]
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl
  rw [coded, subdivided, SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj, key, key,
    (rename e edge).injective.ne_iff]

/-- **The theorem.** -/
theorem main : Statement := by
  intro V _ G _ r hG hcard
  obtain ⟨t, par, hpar, e, edge, ht, he, hedge⟩ := exists_code hG r
  subst he
  rw [← isEPositive_congr (rename e edge) (rename_adj hpar e edge hedge)]
  exact not_isEPositive_coded hpar (by omega)

end SubdividedTrees
