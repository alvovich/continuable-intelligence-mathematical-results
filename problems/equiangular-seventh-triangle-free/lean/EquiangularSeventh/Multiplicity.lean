import EquiangularSeventh.CubicBound
import EquiangularSeventh.Discharging

/-!
# The multiplicity of the eigenvalue 3 and peeling

M1: under `Q = 3I + J/2 - A ⪰ 0`, a vector supported on `S` with Rayleigh quotient above `3`
bounds the multiplicity of the eigenvalue `3` of `A` by `|N[S]|`. Peeling: vertices of degree at
most one are removed one by one, and the discharging bound passes to the remaining graph.
-/

namespace EquiangularSeventh.KClass

open Matrix Module WithLp

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The closed neighbourhood `N[S] = S ∪ N(S)`. -/
def NS (S : Finset V) : Finset V := S ∪ S.biUnion (fun s => G.neighborFinset s)

theorem mem_NS {S : Finset V} {x : V} : x ∈ NS G S ↔ x ∈ S ∨ ∃ s ∈ S, G.Adj s x := by
  simp [NS, SimpleGraph.mem_neighborFinset]

omit [DecidableEq V] in
theorem quad_abs (g : V → ℝ) :
    g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) ≤ (fun x => |g x|) ⬝ᵥ (G.adjMatrix ℝ *ᵥ fun x => |g x|) := by
  classical
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hA : 0 ≤ G.adjMatrix ℝ i j := by
    rw [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  have h1 : g i * g j ≤ |g i| * |g j| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h2 := mul_le_mul_of_nonneg_left h1 hA
  nlinarith [h2]

/-- **M1.** Under `Q = 3I + J/2 - A ⪰ 0`, if some `y` supported on `S` has `yᵀAy > 3 yᵀy`, then
every
eigenvector of `3` vanishing on `N[S]` is zero. -/
theorem eig_zero (hQ : ∀ g : V → ℝ,
      g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) ≤ 3 * (g ⬝ᵥ g) + (∑ x, g x) ^ 2 / 2)
    (S : Finset V) (y : V → ℝ) (hy : ∀ x, y x ≠ 0 → x ∈ S)
    (hyA : 3 * (y ⬝ᵥ y) < y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y))
    (f : V → ℝ) (hf : G.adjMatrix ℝ *ᵥ f = (3 : ℝ) • f) (hf0 : ∀ x ∈ NS G S, f x = 0) :
    f = 0 := by
  set A := G.adjMatrix ℝ with hAdef
  set a : V → ℝ := fun x => |y x| with ha
  set b : V → ℝ := fun x => |f x| with hb
  have haa : a ⬝ᵥ a = y ⬝ᵥ y := by simp only [ha, dotProduct, abs_mul_abs_self]
  have hbb : b ⬝ᵥ b = f ⬝ᵥ f := by simp only [hb, dotProduct, abs_mul_abs_self]
  have haA : 3 * (a ⬝ᵥ a) < a ⬝ᵥ (A *ᵥ a) := by
    rw [haa]
    exact lt_of_lt_of_le hyA (quad_abs G y)
  have hbA : 3 * (b ⬝ᵥ b) ≤ b ⬝ᵥ (A *ᵥ b) := by
    rw [hbb]
    have h1 : f ⬝ᵥ (A *ᵥ f) = 3 * (f ⬝ᵥ f) := by
      rw [hf, dotProduct_smul, smul_eq_mul]
    rw [← h1]
    exact quad_abs G f
  -- supports
  have hbS : ∀ x, b x ≠ 0 → x ∉ NS G S := by
    intro x hx hxN
    apply hx
    simp [hb, hf0 x hxN]
  have haS : ∀ x, a x ≠ 0 → x ∈ S := by
    intro x hx
    apply hy x
    intro h0
    apply hx
    simp [ha, h0]
  have hcross : ∀ i j, a i * (A i j * b j) = 0 := by
    intro i j
    by_cases hai : a i = 0
    · rw [hai, zero_mul]
    by_cases hbj : b j = 0
    · rw [hbj, mul_zero, mul_zero]
    have hAij : A i j = 0 := by
      rw [hAdef, SimpleGraph.adjMatrix_apply, if_neg]
      intro hadj
      exact hbS j hbj ((mem_NS G).2 (Or.inr ⟨i, haS i hai, hadj⟩))
    rw [hAij, zero_mul, mul_zero]
  have hab : a ⬝ᵥ (A *ᵥ b) = 0 := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => hcross i j
  have hba : b ⬝ᵥ (A *ᵥ a) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hAdef, SimpleGraph.transpose_adjMatrix,
      dotProduct_comm]
    exact hab
  have habd : a ⬝ᵥ b = 0 := by
    simp only [dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hai : a i = 0
    · rw [hai, zero_mul]
    · have : b i = 0 := by
        by_contra hbi
        exact hbS i hbi ((mem_NS G).2 (Or.inl (haS i hai)))
      rw [this, mul_zero]
  by_contra hne
  have hex : ∃ j, f j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨j, hj⟩ := hex
  have hbpos : 0 < ∑ x, b x := by
    have h1 : 0 < b j := abs_pos.2 hj
    have h2 := Finset.single_le_sum (fun x _ => abs_nonneg (f x)) (Finset.mem_univ j)
    exact lt_of_lt_of_le h1 h2
  set s : ℝ := -(∑ x, a x) / (∑ x, b x) with hs
  have hsum : ∑ x, (a + s • b) x = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hs]
    field_simp
    ring
  have hg := hQ (a + s • b)
  rw [hsum] at hg
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, hab, hba, habd, dotProduct_comm b a] at hg
  nlinarith [sq_nonneg s, mul_nonneg (sq_nonneg s) (sub_nonneg.2 hbA)]

/-- **M1, multiplicity form.** `dim ker (A - 3) ≤ |N[S]|`. -/
theorem finrank_le_NS (hQ : ∀ g : V → ℝ,
      g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) ≤ 3 * (g ⬝ᵥ g) + (∑ x, g x) ^ 2 / 2)
    (S : Finset V) (y : V → ℝ) (hy : ∀ x, y x ≠ 0 → x ∈ S)
    (hyA : 3 * (y ⬝ᵥ y) < y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) :
    finrank ℝ (CubicBound.eig3 (G.adjMatrix ℝ)) ≤ (NS G S).card := by
  let L : CubicBound.eig3 (G.adjMatrix ℝ) →ₗ[ℝ] (↥(NS G S) → ℝ) :=
    { toFun := fun f x => ofLp (f : EuclideanSpace ℝ V) x
      map_add' := by
        intro f g
        ext x
        simp
      map_smul' := by
        intro c f
        ext x
        simp }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h0 := eig_zero G hQ S y hy hyA (ofLp (f : EuclideanSpace ℝ V)) f.2 (by
      intro x hx
      have := congrFun hf ⟨x, hx⟩
      simpa [L] using this)
    apply Subtype.ext
    apply WithLp.ofLp_injective
    simpa using h0
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h

end EquiangularSeventh.KClass

/-! ## Peeling vertices of degree at most one -/

namespace EquiangularSeventh.KClass

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `G` restricted to the edges inside `S` (a spanning subgraph). -/
def GS (S : Finset V) : SimpleGraph V where
  Adj a b := a ∈ S ∧ b ∈ S ∧ G.Adj a b
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.2.2⟩

/-- Adjacency in `GS G S` is decidable. -/
instance (S : Finset V) : DecidableRel (GS G S).Adj := fun a b =>
  inferInstanceAs (Decidable (a ∈ S ∧ b ∈ S ∧ G.Adj a b))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem GS_adj {S : Finset V} {a b : V} : (GS G S).Adj a b ↔ a ∈ S ∧ b ∈ S ∧ G.Adj a b :=
  Iff.rfl

theorem GS_nbr_sub (S : Finset V) (v : V) :
    (GS G S).neighborFinset v ⊆ G.neighborFinset v := by
  classical
  classical
  intro u hu
  rw [SimpleGraph.mem_neighborFinset] at hu ⊢
  exact ((GS_adj G).1 hu).2.2

theorem GS_deg_le (S : Finset V) (v : V) : (GS G S).degree v ≤ G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card (GS_nbr_sub G S v)

theorem GS_deg_zero (S : Finset V) (v : V) (hv : v ∉ S) : (GS G S).degree v = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
  ext u
  simp only [SimpleGraph.mem_neighborFinset, GS_adj, Finset.notMem_empty, iff_false]
  exact fun h => hv h.1

omit [DecidableEq V] in
theorem deg_eq_sum (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) :
    (H.degree u : ℚ) = ∑ w, if H.Adj u w then (1 : ℚ) else 0 := by
  classical
  have h : H.degree u = ∑ w, if H.Adj u w then 1 else 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      Finset.card_filter]
  simp only [h, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem deg_split (S : Finset V) (v : V) :
    ∑ u, ((GS G S).degree u : ℚ) = ∑ u, ((GS G (S.erase v)).degree u : ℚ) +
      2 * (GS G S).degree v := by
  have key : ∀ u w, (if (GS G S).Adj u w then (1 : ℚ) else 0) =
      (if (GS G (S.erase v)).Adj u w then 1 else 0) +
        (if (GS G S).Adj u w ∧ u = v then 1 else 0) +
          (if (GS G S).Adj u w ∧ w = v then 1 else 0) := by
    intro u w
    by_cases h : (GS G S).Adj u w
    · have h' := (GS_adj G).1 h
      by_cases hu : u = v
      · have hw : w ≠ v := fun hw => G.ne_of_adj h'.2.2 (hu.trans hw.symm)
        have h1 : ¬ (GS G (S.erase v)).Adj u w := fun h1 =>
          (Finset.mem_erase.1 ((GS_adj G).1 h1).1).1 hu
        rw [if_pos h, if_neg h1, if_pos ⟨h, hu⟩, if_neg (fun h2 => hw h2.2)]
        ring
      · by_cases hw : w = v
        · have h1 : ¬ (GS G (S.erase v)).Adj u w := fun h1 =>
            (Finset.mem_erase.1 ((GS_adj G).1 h1).2.1).1 hw
          rw [if_pos h, if_neg h1, if_neg (fun h2 => hu h2.2), if_pos ⟨h, hw⟩]
          ring
        · have h1 : (GS G (S.erase v)).Adj u w :=
            (GS_adj G).2 ⟨Finset.mem_erase.2 ⟨hu, h'.1⟩, Finset.mem_erase.2 ⟨hw, h'.2.1⟩, h'.2.2⟩
          rw [if_pos h, if_pos h1, if_neg (fun h2 => hu h2.2), if_neg (fun h2 => hw h2.2)]
          ring
    · have h1 : ¬ (GS G (S.erase v)).Adj u w := fun h1 => by
        have h1' := (GS_adj G).1 h1
        exact h ((GS_adj G).2
          ⟨(Finset.mem_erase.1 h1'.1).2, (Finset.mem_erase.1 h1'.2.1).2, h1'.2.2⟩)
      rw [if_neg h, if_neg h1, if_neg (fun h2 => h h2.1), if_neg (fun h2 => h h2.1)]
      ring
  have hA : ∑ u, ∑ w, (if (GS G S).Adj u w ∧ u = v then (1 : ℚ) else 0) =
      (GS G S).degree v := by
    rw [deg_eq_sum, Finset.sum_eq_single v]
    · exact Finset.sum_congr rfl fun w _ => if_congr (and_iff_left rfl) rfl rfl
    · intro u _ hu
      exact Finset.sum_eq_zero fun w _ => if_neg fun h => hu h.2
    · simp
  have hB : ∑ u, ∑ w, (if (GS G S).Adj u w ∧ w = v then (1 : ℚ) else 0) =
      (GS G S).degree v := by
    rw [deg_eq_sum]
    have e : ∀ u, ∑ w, (if (GS G S).Adj u w ∧ w = v then (1 : ℚ) else 0) =
        if (GS G S).Adj v u then 1 else 0 := by
      intro u
      rw [Finset.sum_eq_single v]
      · exact if_congr ⟨fun h => h.1.symm, fun h => ⟨h.symm, rfl⟩⟩ rfl rfl
      · intro w _ hw
        exact if_neg fun h => hw h.2
      · simp
    rw [Finset.sum_congr rfl fun u _ => e u]
  simp only [deg_eq_sum (GS G S), deg_eq_sum (GS G (S.erase v))]
  rw [show ∑ u, ∑ w, (if (GS G S).Adj u w then (1 : ℚ) else 0) =
      ∑ u, ∑ w, ((if (GS G (S.erase v)).Adj u w then 1 else 0) +
        (if (GS G S).Adj u w ∧ u = v then 1 else 0) +
          (if (GS G S).Adj u w ∧ w = v then 1 else 0)) from
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => key u w]
  simp only [Finset.sum_add_distrib]
  rw [hA, hB, deg_eq_sum (GS G S) v]
  ring

theorem term_mono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 9) :
    (1 : ℚ) / (10 - a) ≤ 1 / (10 - b) := by
  have h1 : (a : ℚ) ≤ b := by exact_mod_cast hab
  have h2 : (b : ℚ) ≤ 9 := by exact_mod_cast hb
  apply one_div_le_one_div_of_le <;> linarith

theorem term_nonneg {b : ℕ} (hb : b ≤ 9) : (0 : ℚ) ≤ 1 / (10 - b) := by
  have h2 : (b : ℚ) ≤ 9 := by exact_mod_cast hb
  apply div_nonneg zero_le_one
  linarith

theorem GS_sum_le (hdeg : ∀ v, G.degree v ≤ 9) (S : Finset V) (T T' : Finset V)
    (hT : T ⊆ T') :
    ∑ u ∈ T, (1 : ℚ) / (10 - (GS G S).degree u) ≤ ∑ u ∈ T', (1 : ℚ) / (10 - G.degree u) :=
  le_trans (Finset.sum_le_sum fun u _ => term_mono (GS_deg_le G S u) (hdeg u))
    (Finset.sum_le_sum_of_subset_of_nonneg hT fun u _ _ => term_nonneg (hdeg u))

theorem GS_vtx (hdeg : ∀ v, G.degree v ≤ 9)
    (hV : ∀ v, ∑ u ∈ G.neighborFinset v, (1 : ℚ) / (10 - G.degree u) < 1) (S : Finset V) (v : V) :
    ∑ u ∈ (GS G S).neighborFinset v, (1 : ℚ) / (10 - (GS G S).degree u) < 1 :=
  lt_of_le_of_lt (GS_sum_le G hdeg S _ _ (GS_nbr_sub G S v)) (hV v)

theorem GS_edge (hdeg : ∀ v, G.degree v ≤ 9)
    (hV : ∀ v, ∑ u ∈ G.neighborFinset v, (1 : ℚ) / (10 - G.degree u) < 1)
    (hE : ∀ u v, G.Adj u v →
      1 < 9 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℚ) / (10 - G.degree x)) *
        (1 - ∑ x ∈ (G.neighborFinset v).erase u, (1 : ℚ) / (10 - G.degree x)))
    (S : Finset V) (u v : V) (huv : (GS G S).Adj u v) :
    1 < 9 * (1 - ∑ x ∈ ((GS G S).neighborFinset u).erase v,
        (1 : ℚ) / (10 - (GS G S).degree x)) *
      (1 - ∑ x ∈ ((GS G S).neighborFinset v).erase u, (1 : ℚ) / (10 - (GS G S).degree x)) := by
  have hG := hE u v ((GS_adj G).1 huv).2.2
  have a1 := GS_sum_le G hdeg S _ _ (Finset.erase_subset_erase v (GS_nbr_sub G S u))
  have a2 := GS_sum_le G hdeg S _ _ (Finset.erase_subset_erase u (GS_nbr_sub G S v))
  have b1 : ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℚ) / (10 - G.degree x) ≤
      ∑ x ∈ G.neighborFinset u, (1 : ℚ) / (10 - G.degree x) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun x _ _ => term_nonneg (hdeg x)
  have b2 : ∑ x ∈ (G.neighborFinset v).erase u, (1 : ℚ) / (10 - G.degree x) ≤
      ∑ x ∈ G.neighborFinset v, (1 : ℚ) / (10 - G.degree x) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun x _ _ => term_nonneg (hdeg x)
  have c1 := hV u
  have c2 := hV v
  generalize ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℚ) / (10 - G.degree x) = p at *
  generalize ∑ x ∈ (G.neighborFinset v).erase u, (1 : ℚ) / (10 - G.degree x) = q at *
  generalize ∑ x ∈ ((GS G S).neighborFinset u).erase v, (1 : ℚ) / (10 - (GS G S).degree x) = p' at *
  generalize ∑ x ∈ ((GS G S).neighborFinset v).erase u, (1 : ℚ) / (10 - (GS G S).degree x) = q' at *
  have hp : 0 < 1 - p := by linarith
  have hq : 0 < 1 - q := by linarith
  have h := mul_le_mul (show 1 - p ≤ 1 - p' by linarith) (show 1 - q ≤ 1 - q' by linarith)
    hq.le (by linarith)
  nlinarith

theorem GS_le7 (hdeg : ∀ v, G.degree v ≤ 9)
    (hV : ∀ v, ∑ u ∈ G.neighborFinset v, (1 : ℚ) / (10 - G.degree u) < 1) (S : Finset V)
    (hmin : ∀ v ∈ S, 2 ≤ (GS G S).degree v) (v : V) : (GS G S).degree v ≤ 7 := by
  have h1 := GS_vtx G hdeg hV S v
  have h2 : ∑ _u ∈ (GS G S).neighborFinset v, (1 / 8 : ℚ) ≤
      ∑ u ∈ (GS G S).neighborFinset v, (1 : ℚ) / (10 - (GS G S).degree u) := by
    refine Finset.sum_le_sum fun u hu => ?_
    have huS : u ∈ S := ((GS_adj G).1 ((SimpleGraph.mem_neighborFinset _ _ _).1 hu)).2.1
    have h2u : (2 : ℚ) ≤ (GS G S).degree u := by exact_mod_cast hmin u huS
    have h9 : ((GS G S).degree u : ℚ) ≤ 9 := by exact_mod_cast (GS_deg_le G S u).trans (hdeg u)
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul] at h2
  have h3 : ((GS G S).degree v : ℚ) < 8 := by linarith
  have h4 : (GS G S).degree v < 8 := by exact_mod_cast h3
  omega

/-- **Peeling.** Under the strict tests and `Δ ≤ 9`, every `S` spans at most `(223/100)|S|` edges.
-/
theorem peel (hdeg : ∀ v, G.degree v ≤ 9)
    (hV : ∀ v, ∑ u ∈ G.neighborFinset v, (1 : ℚ) / (10 - G.degree u) < 1)
    (hE : ∀ u v, G.Adj u v →
      1 < 9 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℚ) / (10 - G.degree x)) *
        (1 - ∑ x ∈ (G.neighborFinset v).erase u, (1 : ℚ) / (10 - G.degree x)))
    (S : Finset V) : ∑ v, ((GS G S).degree v : ℚ) ≤ 223/50 * S.card := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hex : ∃ v ∈ S, (GS G S).degree v ≤ 1
    · obtain ⟨v, hvS, hv1⟩ := hex
      have h1 := ih (S.erase v) (Finset.erase_ssubset hvS)
      have h2 := deg_split G S v
      have h3 : ((S.erase v).card : ℚ) = S.card - 1 := by
        rw [Finset.card_erase_of_mem hvS]
        have : 1 ≤ S.card := Finset.card_pos.2 ⟨v, hvS⟩
        push_cast [Nat.cast_sub this]
        ring
      have h4 : ((GS G S).degree v : ℚ) ≤ 1 := by exact_mod_cast hv1
      rw [h3] at h1
      linarith
    · push Not at hex
      have hmin : ∀ v ∈ S, 2 ≤ (GS G S).degree v := fun v hv => hex v hv
      have hA := Discharging.lemmaA0 (GS G S) (fun v => by
          by_cases hv : v ∈ S
          · exact Or.inr ⟨hmin v hv, GS_le7 G hdeg hV S hmin v⟩
          · exact Or.inl (GS_deg_zero G S v hv))
        (GS_vtx G hdeg hV S) (GS_edge G hdeg hV hE S)
      have hsub : univ.filter (fun v => (GS G S).degree v ≠ 0) ⊆ S := by
        intro v hv
        by_contra hvS
        exact (Finset.mem_filter.1 hv).2 (GS_deg_zero G S v hvS)
      have hc : ((univ.filter (fun v => (GS G S).degree v ≠ 0)).card : ℚ) ≤ S.card := by
        exact_mod_cast Finset.card_le_card hsub
      linarith

/-- The whole graph: `∑_v d_v ≤ (223/50) n`. -/
theorem peel_univ (hdeg : ∀ v, G.degree v ≤ 9)
    (hV : ∀ v, ∑ u ∈ G.neighborFinset v, (1 : ℚ) / (10 - G.degree u) < 1)
    (hE : ∀ u v, G.Adj u v →
      1 < 9 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℚ) / (10 - G.degree x)) *
        (1 - ∑ x ∈ (G.neighborFinset v).erase u, (1 : ℚ) / (10 - G.degree x))) :
    ∑ v, (G.degree v : ℚ) ≤ 223/50 * Fintype.card V := by
  have h := peel G hdeg hV hE univ
  have e : ∀ v, (GS G univ).degree v = G.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp [SimpleGraph.mem_neighborFinset, GS_adj]
  simp only [e, Finset.card_univ] at h
  exact h

end EquiangularSeventh.KClass
