import EquiangularSeventh.MaxDegree
import EquiangularSeventh.Components
import EquiangularSeventh.ExitEdges

/-!
# Removing connectivity, the case of a vector above `3`, and the triangle-free bound

If some `y` has `yᵀ A y > 3 yᵀ y`, take a closed set `C` (closed under adjacency) of minimal size
carrying such a `y`. Minimality makes every small set meeting `C` have an exit edge inside `C`; the
graph `G₀ = G|C` (other vertices isolated) satisfies `KHyp` and `ExitHyp`, so `k_branch'` bounds
`dim ker (A₀ - 3)`, and restriction to `C` embeds `ker (A - 3)` into it (`eig_zero`). With the case
`A ≤ 3I` this gives `dim ker Q ≤ n/4 - 1` without connectivity.
-/

namespace EquiangularSeventh.Unconnected

open Matrix Module Finset GramBridge KClass
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A set closed under adjacency. -/
def Closed (S : Finset V) : Prop := ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S

/-- Restriction of a vector to `S`. -/
def rst (S : Finset V) (y : V → ℝ) : V → ℝ := fun i => if i ∈ S then y i else 0

omit [Fintype V] in
theorem rst_supp (C : Finset V) (y : V → ℝ) (x : V) (hx : rst C y x ≠ 0) : x ∈ C ∧ y x ≠ 0 := by
  classical
  simp only [rst] at hx
  split_ifs at hx with h
  · exact ⟨h, hx⟩
  · exact absurd rfl hx

theorem split_quad {S : Finset V} (hS : Closed G S) (y : V → ℝ) :
    y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = rst S y ⬝ᵥ (G.adjMatrix ℝ *ᵥ rst S y) +
      rst Sᶜ y ⬝ᵥ (G.adjMatrix ℝ *ᵥ rst Sᶜ y) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [rst, Finset.mem_compl, SimpleGraph.adjMatrix_apply]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases ha : G.Adj i j
  · simp [hi, hj, ha]
  · simp [hi, hj, ha]
  · exact absurd (hS i hi j ha) hj
  · simp [hi, hj, ha]
  · exact absurd (hS j hj i ha.symm) hi
  · simp [hi, hj, ha]
  · simp [hi, hj, ha]
  · simp [hi, hj, ha]

theorem split_dot (S : Finset V) (y : V → ℝ) :
    y ⬝ᵥ y = rst S y ⬝ᵥ rst S y + rst Sᶜ y ⬝ᵥ rst Sᶜ y := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rst, Finset.mem_compl]
  by_cases hi : i ∈ S <;> simp [hi]

theorem split_ray {S : Finset V} (hS : Closed G S) (y : V → ℝ)
    (h : 3 * (y ⬝ᵥ y) < y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) :
    3 * (rst S y ⬝ᵥ rst S y) < rst S y ⬝ᵥ (G.adjMatrix ℝ *ᵥ rst S y) ∨
      3 * (rst Sᶜ y ⬝ᵥ rst Sᶜ y) < rst Sᶜ y ⬝ᵥ (G.adjMatrix ℝ *ᵥ rst Sᶜ y) := by
  by_contra hc
  push Not at hc
  have h1 := split_quad G hS y
  have h2 := split_dot S y
  linarith [hc.1, hc.2]

omit [DecidableEq V] in
/-- A minimal closed set carrying a vector with Rayleigh quotient `> 3`. -/
theorem exists_min (hy : ∃ y : V → ℝ, 3 * (y ⬝ᵥ y) < y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) :
    ∃ C : Finset V, Closed G C ∧
      (∃ y : V → ℝ, (∀ x, y x ≠ 0 → x ∈ C) ∧ 3 * (y ⬝ᵥ y) < y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) ∧
      ∀ T : Finset V, Closed G T → T ⊆ C → T.Nonempty → T.card < C.card → False := by
  classical
  classical
  have hP : ∃ k, ∃ C : Finset V, C.card = k ∧ Closed G C ∧
      ∃ y : V → ℝ, (∀ x, y x ≠ 0 → x ∈ C) ∧ 3 * (y ⬝ᵥ y) < y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by
    obtain ⟨y, hy⟩ := hy
    exact ⟨_, univ, rfl, fun a _ b _ => Finset.mem_univ b, y, fun x _ => Finset.mem_univ x, hy⟩
  obtain ⟨C, hcard, hC, y, hys, hyR⟩ := Nat.find_spec hP
  refine ⟨C, hC, ⟨y, hys, hyR⟩, fun T hT hTC hTne hTcard => ?_⟩
  rcases split_ray G hT y hyR with h | h
  · have := Nat.find_min' hP ⟨T, rfl, hT, rst T y, fun x hx => (rst_supp T y x hx).1, h⟩
    omega
  · have hD : Closed G (C \ T) := by
      intro a ha b hab
      rw [Finset.mem_sdiff] at ha ⊢
      exact ⟨hC a ha.1 b hab, fun hb => ha.2 (hT b hb a hab.symm)⟩
    have hDcard : (C \ T).card < C.card := by
      rw [Finset.card_sdiff_of_subset hTC]
      have := hTne.card_pos
      omega
    have := Nat.find_min' hP ⟨C \ T, rfl, hD, rst Tᶜ y, fun x hx => by
      obtain ⟨h1, h2⟩ := rst_supp Tᶜ y x hx
      exact Finset.mem_sdiff.2 ⟨hys x h2, Finset.mem_compl.1 h1⟩, h⟩
    omega

/-- `G` restricted to the closed set `C`. -/
def G0 (C : Finset V) (hC : Closed G C) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ C
  symm := ⟨fun a b h => ⟨h.1.symm, hC a h.2 b h.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- Adjacency in `G0 G C hC` is decidable. -/
instance (C : Finset V) (hC : Closed G C) : DecidableRel (G0 G C hC).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj a b ∧ a ∈ C))

variable {G}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem G0_adj {C : Finset V} {hC : Closed G C} {a b : V} :
    (G0 G C hC).Adj a b ↔ G.Adj a b ∧ a ∈ C := Iff.rfl

theorem G0_deg_le {C : Finset V} (hC : Closed G C) (a : V) : (G0 G C hC).degree a ≤ G.degree a := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun x hx => ?_
  rw [SimpleGraph.mem_neighborFinset] at hx ⊢
  exact hx.1

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem G0_trifree {C : Finset V} (hC : Closed G C) (htf : TriFree G) : TriFree (G0 G C hC) :=
  fun a b c h1 h2 h3 => htf a b c h1.1 h2.1 h3.1

theorem rst_dot_le (C : Finset V) (y : V → ℝ) : rst C y ⬝ᵥ rst C y ≤ y ⬝ᵥ y := by
  classical
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [rst]
  split_ifs
  · exact le_refl _
  · simp only [mul_zero]
    exact mul_self_nonneg _

theorem quad_G0 {C : Finset V} (hC : Closed G C) (y : V → ℝ) :
    y ⬝ᵥ ((G0 G C hC).adjMatrix ℝ *ᵥ y) = rst C y ⬝ᵥ (G.adjMatrix ℝ *ᵥ rst C y) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [rst, SimpleGraph.adjMatrix_apply, G0_adj]
  by_cases hi : i ∈ C <;> by_cases ha : G.Adj i j
  · simp [hi, ha, hC i hi j ha]
  · simp [hi, ha]
  · simp [hi, ha]
  · simp [hi, ha]

theorem khyp_G0 {C : Finset V} (hC : Closed G C) (hK : KHyp G) : KHyp (G0 G C hC) := by
  intro S hS y hy
  set S' := S.filter (· ∈ C) with hS'
  have hsub : NS G S' ⊆ NS (G0 G C hC) S := by
    intro x hx
    rw [mem_NS] at hx ⊢
    rcases hx with h | ⟨s, hs, hsx⟩
    · exact Or.inl (Finset.mem_filter.1 h).1
    · exact Or.inr ⟨s, (Finset.mem_filter.1 hs).1,
        (show (G0 G C hC).Adj s x from ⟨hsx, (Finset.mem_filter.1 hs).2⟩)⟩
  have hcard := Finset.card_le_card hsub
  have h1 := hK S' (by omega) (rst C y) (fun x hx => by
    obtain ⟨hxC, hyx⟩ := rst_supp C y x hx
    exact Finset.mem_filter.2 ⟨hy x hyx, hxC⟩)
  rw [quad_G0 hC]
  have h2 := rst_dot_le C y
  linarith

theorem big_of_khyp {C : Finset V} (hC : Closed G C) (hK : KHyp G) (y : V → ℝ)
    (hys : ∀ x, y x ≠ 0 → x ∈ C) (hyR : 3 * (y ⬝ᵥ y) < y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) :
    Fintype.card V < 4 * (C.card + 2) := by
  by_contra h
  push Not at h
  have hNS : NS G C ⊆ C := by
    intro x hx
    rw [mem_NS] at hx
    rcases hx with h | ⟨s, hs, hsx⟩
    · exact h
    · exact hC s hs x hsx
  have := Finset.card_le_card hNS
  have h1 := hK C (by omega) y hys
  linarith

theorem exit_G0 {C : Finset V} (hC : Closed G C)
    (hmin : ∀ T : Finset V, Closed G T → T ⊆ C → T.Nonempty → T.card < C.card → False)
    (hbig : Fintype.card V < 4 * (C.card + 2)) : ExitHyp (G0 G C hC) := by
  intro T ⟨s, hsT, hspos⟩ hT
  by_contra hno
  push Not at hno
  obtain ⟨w0, hw0⟩ := ((G0 G C hC).degree_pos_iff_exists_adj s).1 hspos
  set T' := T.filter (· ∈ C) with hT'
  refine hmin T' ?_ (fun x hx => (Finset.mem_filter.1 hx).2)
    ⟨s, Finset.mem_filter.2 ⟨hsT, hw0.2⟩⟩ ?_
  · intro a ha b hab
    have haT := (Finset.mem_filter.1 ha).1
    have haC := (Finset.mem_filter.1 ha).2
    refine Finset.mem_filter.2 ⟨?_, hC a haC b hab⟩
    by_contra hb
    exact hno a haT b hb ⟨hab, haC⟩
  · have := Finset.card_filter_le T (· ∈ C)
    rw [← hT'] at this
    omega

theorem eig_le_G0 {C : Finset V} (hC : Closed G C)
    (hQ : ∀ g : V → ℝ, g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) ≤ 3 * (g ⬝ᵥ g) + (∑ x, g x) ^ 2 / 2)
    (y : V → ℝ) (hys : ∀ x, y x ≠ 0 → x ∈ C)
    (hyR : 3 * (y ⬝ᵥ y) < y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) :
    finrank ℝ (CubicBound.eig3 (G.adjMatrix ℝ)) ≤
      finrank ℝ (CubicBound.eig3 ((G0 G C hC).adjMatrix ℝ)) := by
  have hmem : ∀ F : V → ℝ, G.adjMatrix ℝ *ᵥ F = (3 : ℝ) • F →
      (G0 G C hC).adjMatrix ℝ *ᵥ rst C F = (3 : ℝ) • rst C F := by
    intro F hF
    funext u
    have e : ∀ j, (G0 G C hC).adjMatrix ℝ u j * rst C F j =
        if u ∈ C then G.adjMatrix ℝ u j * F j else 0 := by
      intro j
      simp only [rst, SimpleGraph.adjMatrix_apply, G0_adj]
      by_cases hu : u ∈ C <;> by_cases ha : G.Adj u j
      · simp [hu, ha, hC u hu j ha]
      · simp [hu, ha]
      · simp [hu, ha]
      · simp [hu, ha]
    have hFu := congrFun hF u
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hFu ⊢
    rw [Finset.sum_congr rfl fun j _ => e j]
    simp only [rst]
    by_cases hu : u ∈ C
    · simp only [hu, if_true]
      exact hFu
    · simp [hu]
  let L : CubicBound.eig3 (G.adjMatrix ℝ) →ₗ[ℝ] CubicBound.eig3 ((G0 G C hC).adjMatrix ℝ) :=
    { toFun := fun f => ⟨WithLp.toLp 2 (rst C (WithLp.ofLp (f : EuclideanSpace ℝ V))), by
        change (G0 G C hC).adjMatrix ℝ *ᵥ WithLp.ofLp (WithLp.toLp 2 _) =
          (3 : ℝ) • WithLp.ofLp (WithLp.toLp 2 _)
        simpa using hmem _ f.2⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        apply WithLp.ofLp_injective
        funext i
        by_cases hi : i ∈ C <;> simp [rst, hi]
      map_smul' := by
        intro c f
        apply Subtype.ext
        apply WithLp.ofLp_injective
        funext i
        by_cases hi : i ∈ C <;> simp [rst, hi] }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hF : G.adjMatrix ℝ *ᵥ WithLp.ofLp (f : EuclideanSpace ℝ V) =
        (3 : ℝ) • WithLp.ofLp (f : EuclideanSpace ℝ V) := f.2
    have h0 : ∀ x ∈ NS G C, WithLp.ofLp (f : EuclideanSpace ℝ V) x = 0 := by
      intro x hx
      have hxC : x ∈ C := by
        rw [mem_NS] at hx
        rcases hx with h | ⟨s, hs, hsx⟩
        · exact h
        · exact hC s hs x hsx
      have := congrArg (fun z : CubicBound.eig3 ((G0 G C hC).adjMatrix ℝ) =>
        WithLp.ofLp (z : EuclideanSpace ℝ V) x) hf
      simpa [L, rst, hxC] using this
    have := eig_zero G hQ C y hys hyR _ hF h0
    apply Subtype.ext
    apply WithLp.ofLp_injective
    simpa using this
  exact LinearMap.finrank_le_finrank_of_injective hinj

variable (G)

/-- **The kernel bound without connectivity.** `Q ⪰ 0`, `n ≥ 1129`, `Δ ≤ 9`, triangle-free give
`dim ker Q ≤ n/4 - 1`. -/
theorem kerQ_noconn
    (hQ : ∀ g : V → ℝ, g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) ≤ 3 * (g ⬝ᵥ g) + (∑ x, g x) ^ 2 / 2)
    (hn : 1129 ≤ Fintype.card V) (hΔ9 : ∀ v, G.degree v ≤ 9) (htf : TriFree G) :
    (finrank ℝ (kerMat (Qm (G.adjMatrix ℝ))) : ℝ) ≤ Fintype.card V / 4 - 1 := by
  by_cases hA3 : ∀ y : V → ℝ, y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 3 * (y ⬝ᵥ y)
  · exact kerQ_caseII G hA3 (by omega)
  have hy : ∃ y : V → ℝ, 3 * (y ⬝ᵥ y) < y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by
    push Not at hA3
    exact hA3
  have hm : (finrank ℝ (CubicBound.eig3 (G.adjMatrix ℝ)) : ℝ) ≤ Fintype.card V / 4 - 2 := by
    by_cases hK : KHyp G
    · obtain ⟨C, hC, ⟨y, hys, hyR⟩, hmin⟩ := exists_min G hy
      have hbig := big_of_khyp hC hK y hys hyR
      have h1 := k_branch' (G0 G C hC) (exit_G0 hC hmin hbig) hn
        (fun v => (G0_deg_le hC v).trans (hΔ9 v)) (G0_trifree hC htf) (khyp_G0 hC hK)
      have h2 := eig_le_G0 hC hQ y hys hyR
      have h2R : (finrank ℝ (CubicBound.eig3 (G.adjMatrix ℝ)) : ℝ) ≤
          finrank ℝ (CubicBound.eig3 ((G0 G C hC).adjMatrix ℝ)) := by exact_mod_cast h2
      linarith
    · exact notk_branch G hQ hK
  have hb := finrank_kerQ_le (G.adjMatrix ℝ)
  have hbR : (finrank ℝ (kerMat (Qm (G.adjMatrix ℝ))) : ℝ) ≤
      finrank ℝ (CubicBound.eig3 (G.adjMatrix ℝ)) + 1 := by exact_mod_cast hb
  linarith

section Lines

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [DecidableEq V] in
/-- The triangle-free bound for a code in Perron switching, without connectivity. -/
theorem perron_rung_tf {v : V → E} (hv : IsCode v) (hP : PerronCode v)
    (hn : 1129 ≤ Fintype.card V) (htf : TriFree (negGraph v)) :
    3 * Fintype.card V + 4 ≤ 4 * finrank ℝ E := by
  classical
  have h1 := card_le_dim_add hv
  have h2 := kerQ_noconn (negGraph v) (hQ_of_code hv) hn (perron_deg_le_nine hv hP hn) htf
  have h1' : (Fintype.card V : ℝ) ≤ finrank ℝ E +
      finrank ℝ (kerMat (Qm ((negGraph v).adjMatrix ℝ))) := by exact_mod_cast h1
  have h4 : ((3 * Fintype.card V + 4 : ℕ) : ℝ) ≤ ((4 * finrank ℝ E : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h4

omit [DecidableEq V] in
/-- **Lines form, class "the graph of negative pairs of a Perron switching is triangle-free".** -/
theorem lines_rung_tf (v : V → E) (hv : IsCode v) (hn : 1129 ≤ Fintype.card V) :
    (∃ σ : V → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ PerronCode (fun i => σ i • v i)) ∧
    ∀ σ : V → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) → PerronCode (fun i => σ i • v i) →
      (∀ i, (negGraph (fun i => σ i • v i)).degree i ≤ 9) ∧
      (TriFree (negGraph (fun i => σ i • v i)) → 3 * Fintype.card V + 4 ≤ 4 * finrank ℝ E) := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i0⟩ := hne
  exact ⟨perron_switch v i0, fun σ hσ hP => ⟨perron_deg_le_nine (hv.switch σ hσ) hP hn,
    fun htf => perron_rung_tf (hv.switch σ hσ) hP hn htf⟩⟩

end Lines

/-- **The bound in the form of `Statement`.** For `n` unit vectors in `ℝ^d` with pairwise inner
products `±1/7`, if the graph of negative pairs of some Perron switching is triangle-free, then
`n ≤ max(1128, ⌊4(d - 1)/3⌋)`. -/
theorem rung_statement (n d : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)) (hv : IsCode v)
    (hσ : ∃ σ : Fin n → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ PerronCode (fun i => σ i • v i) ∧
      TriFree (negGraph (fun i => σ i • v i))) :
    n ≤ max 1128 (4 * (d - 1) / 3) := by
  by_cases hn : n ≤ 1128
  · exact le_max_of_le_left hn
  · push Not at hn
    obtain ⟨σ, hs, hP, htf⟩ := hσ
    have h := perron_rung_tf (hv.switch σ hs) hP (by simp; omega) htf
    rw [Fintype.card_fin, finrank_euclideanSpace_fin] at h
    refine le_max_of_le_right ?_
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    omega

end EquiangularSeventh.Unconnected
