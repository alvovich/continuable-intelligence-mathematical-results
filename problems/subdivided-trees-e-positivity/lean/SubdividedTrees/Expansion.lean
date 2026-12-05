import SubdividedTrees.Coefficient

/-!
# Existence of the expansion

A symmetric homogeneous polynomial of degree `N` in `N` variables is a combination of the
products `esymmPart μ`, `μ` a partition of `N` (fundamental theorem of symmetric polynomials,
`MvPolynomial.esymmAlgHom_surjective`). The chromatic polynomial is symmetric and homogeneous,
so the hypothesis of `coeff` is satisfied, and the coefficient theorem holds without it.
-/

set_option autoImplicit false

namespace SubdividedTrees

open Finset MvPolynomial

theorem isHomogeneous_esymm (N k : ℕ) : (esymm (Fin N) ℝ k).IsHomogeneous k := by
  rw [esymm]
  refine IsHomogeneous.sum _ _ _ fun t ht => ?_
  have h := IsHomogeneous.prod t (fun i => (X i : MvPolynomial (Fin N) ℝ)) (fun _ => 1)
    fun i _ => isHomogeneous_X (R := ℝ) i
  rw [mem_powersetCard] at ht
  simpa [ht.2] using h

/-- The parts `i + 1` with multiplicity `m i`. -/
def mparts {N : ℕ} (m : Fin N →₀ ℕ) : Multiset ℕ :=
  (univ : Finset (Fin N)).val.bind fun i => Multiset.replicate (m i) ((i : ℕ) + 1)

theorem mparts_sum {N : ℕ} (m : Fin N →₀ ℕ) :
    (mparts m).sum = ∑ i : Fin N, ((i : ℕ) + 1) * m i := by
  rw [mparts, Multiset.sum_bind]
  simp only [Multiset.sum_replicate, smul_eq_mul]
  rw [← Finset.sum_eq_multiset_sum]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem mparts_esymm {N : ℕ} (m : Fin N →₀ ℕ) :
    ((mparts m).map (esymm (Fin N) ℝ)).prod = ∏ i : Fin N, esymm (Fin N) ℝ ((i : ℕ) + 1) ^ m i := by
  rw [mparts, Multiset.map_bind, Multiset.prod_bind, Finset.prod_eq_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun i _ => ?_
  rw [Multiset.map_replicate, Multiset.prod_replicate]

/-- The partition with parts `i + 1` of multiplicity `m i`. -/
def mpart {N : ℕ} (m : Fin N →₀ ℕ) (h : ∑ i : Fin N, ((i : ℕ) + 1) * m i = N) : N.Partition where
  parts := mparts m
  parts_pos := by
    intro i hi
    rw [mparts, Multiset.mem_bind] at hi
    obtain ⟨j, _, hj⟩ := hi
    rw [Multiset.eq_of_mem_replicate hj]
    omega
  parts_sum := by rw [mparts_sum, h]

theorem aeval_monomial_one {N : ℕ} (m : Fin N →₀ ℕ) :
    aeval (fun i : Fin N => esymm (Fin N) ℝ ((i : ℕ) + 1)) (monomial m (1 : ℝ)) =
      ∏ i : Fin N, esymm (Fin N) ℝ ((i : ℕ) + 1) ^ m i := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype]
  intro i
  exact pow_zero _

/-- **Expansion.** A symmetric homogeneous polynomial of degree `N` in `N` variables is a
combination of the `esymmPart μ`, `μ` a partition of `N`. -/
theorem exists_expansion_of_symmetric (N : ℕ) (p : MvPolynomial (Fin N) ℝ) (hsym : p.IsSymmetric)
    (hhom : p.IsHomogeneous N) :
    ∃ c : N.Partition → ℝ, p = ∑ μ, c μ • esymmPart (Fin N) ℝ μ := by
  classical
  obtain ⟨P, hP⟩ := esymmAlgHom_surjective (σ := Fin N) (n := N) ℝ (by simp) ⟨p, hsym⟩
  have hP' : aeval (fun i : Fin N => esymm (Fin N) ℝ ((i : ℕ) + 1)) P = p := by
    have h := congrArg Subtype.val hP
    rwa [esymmAlgHom_apply] at h
  set E : (Fin N →₀ ℕ) → MvPolynomial (Fin N) ℝ :=
    fun m => ∏ i : Fin N, esymm (Fin N) ℝ ((i : ℕ) + 1) ^ m i with hE
  set w : (Fin N →₀ ℕ) → ℕ := fun m => ∑ i : Fin N, ((i : ℕ) + 1) * m i with hw
  have hEhom : ∀ m, (E m).IsHomogeneous (w m) := fun m =>
    IsHomogeneous.prod univ (fun i : Fin N => esymm (Fin N) ℝ ((i : ℕ) + 1) ^ m i)
      (fun i : Fin N => ((i : ℕ) + 1) * m i) fun i _ => (isHomogeneous_esymm N _).pow (m i)
  have hp1 : p = ∑ m ∈ P.support, MvPolynomial.coeff m P • E m := by
    conv_lhs => rw [← hP', P.as_sum, map_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [show monomial m (MvPolynomial.coeff m P) = MvPolynomial.coeff m P • monomial m (1 : ℝ) by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul, aeval_monomial_one]
  set S := P.support.filter fun m => w m = N with hS
  have hp2 : p = ∑ m ∈ S, MvPolynomial.coeff m P • E m := by
    have h := congrArg (homogeneousComponent N) hp1
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule N p).2 hhom), if_pos rfl,
      map_sum] at h
    rw [h, hS, sum_filter]
    refine sum_congr rfl fun m _ => ?_
    rw [map_smul, homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 (hEhom m))]
    by_cases hm : w m = N
    · rw [if_pos hm.symm, if_pos hm]
    · rw [if_neg (Ne.symm hm), if_neg hm, smul_zero]
  set g : (Fin N →₀ ℕ) → N.Partition := fun m =>
    if h : w m = N then mpart m h else Nat.Partition.indiscrete N with hg
  refine ⟨fun μ => ∑ m ∈ S with g m = μ, MvPolynomial.coeff m P, ?_⟩
  have key : ∀ μ : N.Partition,
      (∑ m ∈ S with g m = μ, MvPolynomial.coeff m P) • esymmPart (Fin N) ℝ μ =
      ∑ m ∈ S with g m = μ, MvPolynomial.coeff m P • E m := by
    intro μ
    rw [sum_smul]
    refine sum_congr rfl fun m hm => ?_
    rw [mem_filter] at hm
    obtain ⟨hmS, hgm⟩ := hm
    rw [hS, mem_filter] at hmS
    rw [← hgm]
    congr 1
    have hgm' : g m = mpart m hmS.2 := by
      rw [hg]
      exact dif_pos hmS.2
    rw [hgm', esymmPart]
    exact mparts_esymm m
  rw [hp2, sum_congr rfl fun μ _ => key μ, sum_fiberwise]

theorem chromatic_isSymmetric {W : Type*} [Fintype W] (H : SimpleGraph W) (N : ℕ) :
    (chromatic H N).IsSymmetric := by
  classical
  intro e
  rw [chromatic, map_sum]
  simp only [map_prod, rename_X]
  refine Finset.sum_nbij' (fun κ => e ∘ κ) (fun κ => e.symm ∘ κ) (fun κ hκ => ?_)
    (fun κ hκ => ?_) (fun κ _ => ?_) (fun κ _ => ?_) (fun κ _ => rfl)
  · simp only [mem_filter, mem_univ, true_and] at hκ ⊢
    intro u v huv h
    exact hκ u v huv (e.injective h)
  · simp only [mem_filter, mem_univ, true_and] at hκ ⊢
    intro u v huv h
    exact hκ u v huv (e.symm.injective h)
  · funext v
    simp
  · funext v
    simp

theorem chromatic_isHomogeneous {W : Type*} [Fintype W] (H : SimpleGraph W) (N : ℕ) :
    (chromatic H N).IsHomogeneous (Fintype.card W) := by
  rw [chromatic]
  refine IsHomogeneous.sum _ _ _ fun κ _ => ?_
  have h := IsHomogeneous.prod univ (fun v => (X (κ v) : MvPolynomial (Fin N) ℝ)) (fun _ => 1)
    fun v _ => isHomogeneous_X (R := ℝ) (κ v)
  simpa using h

/-- The chromatic polynomial of every finite graph has an expansion in the `esymmPart μ`. -/
theorem exists_expansion {W : Type*} [Fintype W] (H : SimpleGraph W) :
    ∃ c : (Fintype.card W).Partition → ℝ,
      chromatic H (Fintype.card W) = ∑ μ, c μ • MvPolynomial.esymmPart (Fin (Fintype.card W)) ℝ μ :=
  exists_expansion_of_symmetric _ _ (chromatic_isSymmetric H _) (chromatic_isHomogeneous H _)

/-- **The coefficient, unconditionally.** There is an expansion, and in every expansion the
coefficient of `(3, 2^(|V| - 1))` is `3 - ∑_{v ≠ r} 2^(deg v)`. -/
theorem coeff_exists (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (r : V) (hG : G.IsTree) :
    ∃ c : (Fintype.card (Vertex G)).Partition → ℝ,
      chromatic (subdivided G r) (Fintype.card (Vertex G)) =
        ∑ μ, c μ • MvPolynomial.esymmPart (Fin (Fintype.card (Vertex G))) ℝ μ ∧
      ∀ μ : (Fintype.card (Vertex G)).Partition, μ.parts = topParts (Fintype.card V - 1) →
        c μ = 3 - ∑ v ∈ univ.filter (· ≠ r), (2 : ℝ) ^ G.degree v := by
  obtain ⟨c, hc⟩ := exists_expansion (subdivided G r)
  exact ⟨c, hc, fun μ hμ => coeff V G r hG c hc μ hμ⟩

end SubdividedTrees
