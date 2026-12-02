import PassiveProjectionProducts.Angle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort

open Filter Topology

namespace PassiveProjectionProducts

namespace Partition

theorem mem_nodes_Icc {a b x : ℝ} (p : Partition a b) (h : x ∈ p.nodes) :
    x ∈ Set.Icc a b := by
  induction p with
  | point a =>
    have he : x = a := by simpa using h
    subst x
    exact ⟨le_rfl, le_rfl⟩
  | @step a c b hac tail ih =>
    rw [nodes_step, List.mem_cons] at h
    rcases h with rfl | ht
    · exact ⟨le_rfl, hac.le.trans tail.le_right⟩
    · exact ⟨hac.le.trans (ih ht).1, (ih ht).2⟩

theorem pairwise_nodes {a b : ℝ} (p : Partition a b) : p.nodes.Pairwise (· < ·) := by
  induction p with
  | point => simp
  | step h tail ih =>
    rw [nodes_step, List.pairwise_cons]
    exact ⟨fun _ hx => h.trans_le (tail.mem_nodes_Icc hx).1, ih⟩

theorem exists_of_interior {a b : ℝ} (hab : a < b) (l : List ℝ)
    (hl : l.Pairwise (· < ·)) (hi : ∀ x ∈ l, x ∈ Set.Ioo a b) :
    ∃ p : Partition a b, p.nodes = a :: l ++ [b] := by
  induction l generalizing a with
  | nil => exact ⟨edge hab, rfl⟩
  | cons c l ih =>
    have hc := hi c List.mem_cons_self
    rw [List.pairwise_cons] at hl
    obtain ⟨tail, ht⟩ := ih hc.2 hl.2 fun x hx =>
      ⟨hl.1 x hx, (hi x (List.mem_cons_of_mem _ hx)).2⟩
    exact ⟨.step hc.1 tail, by simp [ht]⟩

instance {a b : ℝ} : Preorder (Partition a b) where
  le p q := ∀ x ∈ p.nodes, x ∈ q.nodes
  le_refl _ _ h := h
  le_trans _ _ _ hp hq x hx := hq x (hp x hx)

theorem refines_iff {a b : ℝ} (p q : Partition a b) :
    p ≤ q ↔ ∀ x ∈ p.nodes, x ∈ q.nodes := Iff.rfl

noncomputable instance {a b : ℝ} [Fact (a ≤ b)] : Nonempty (Partition a b) :=
  match lt_or_eq_of_le (Fact.out : a ≤ b) with
  | .inl h => ⟨edge h⟩
  | .inr h => ⟨h ▸ .point a⟩

instance {a b : ℝ} : IsDirectedOrder (Partition a b) where
  directed p q := by
    classical
    by_cases hab : a < b
    · let s := (p.nodes.toFinset ∪ q.nodes.toFinset).filter fun x => a < x ∧ x < b
      let l := s.sort (· ≤ ·)
      have hlt : l.Pairwise (· < ·) := (Finset.sortedLT_sort s).pairwise
      have hi (x : ℝ) (hx : x ∈ l) : x ∈ Set.Ioo a b := by
        exact (Finset.mem_filter.mp ((Finset.mem_sort (r := (· ≤ ·))).mp hx)).2
      obtain ⟨r, hr⟩ := exists_of_interior hab l hlt hi
      have hmem (x : ℝ) (hx : x ∈ p.nodes ∨ x ∈ q.nodes) : x ∈ r.nodes := by
        have hcc : x ∈ Set.Icc a b := hx.elim (p.mem_nodes_Icc) (q.mem_nodes_Icc)
        rw [hr]
        by_cases ha : x = a
        · simp [ha]
        by_cases hb : x = b
        · simp [hb]
        have hxs : x ∈ s := Finset.mem_filter.mpr
          ⟨by simpa only [Finset.mem_union, List.mem_toFinset] using hx,
            lt_of_le_of_ne hcc.1 (Ne.symm ha), lt_of_le_of_ne hcc.2 hb⟩
        have hxl : x ∈ l := (Finset.mem_sort (r := (· ≤ ·))).mpr hxs
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hxl)
      exact ⟨r, fun x hx => hmem x (.inl hx), fun x hx => hmem x (.inr hx)⟩
    · have he : a = b := le_antisymm p.le_right (le_of_not_gt hab)
      exact ⟨p, le_rfl, fun x hx => by
        have hc := q.mem_nodes_Icc hx
        rw [← he] at hc
        have he' := le_antisymm hc.2 hc.1
        exact he' ▸ p.left_mem⟩

theorem exists_cosine_near_one {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (p : Partition a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ q, p ≤ q ∧ |q.cosine f - 1| < ε := by
  obtain ⟨n, hn⟩ := (eventually_atTop.mp <|
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop
      (p.energy f / ε + 1))
  have hlarge := hn n le_rfl
  obtain ⟨q, hq, he⟩ := exists_refinement_small_energy hf n p
  refine ⟨q, hq, (q.abs_cosine_sub_one_le f).trans_lt ?_⟩
  have hp : 0 ≤ p.energy f := p.energy_nonneg f
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hb : p.energy f / 2 ^ n < ε := by
    apply (div_lt_iff₀ h2n).mpr
    have hc := (div_le_iff₀ hε).mp (by linarith : p.energy f / ε ≤ (2 : ℝ) ^ n - 1)
    nlinarith
  linarith

end Partition

/-- The first interval contains a block with a quantitative upper bound on the product. -/
theorem exists_cosine_reciprocal_bound {b z : ℝ} (hb : 0 < b) (tail : Partition b z)
    {n : ℕ} (h16 : 16 ≤ n) (hnb : reciprocal (n ^ 2) < b) :
    ∃ q : Partition 0 z, Partition.step hb tail ≤ q ∧
      |q.cosine angle| ≤ Real.exp (-(n : ℝ) / Real.pi ^ 2) := by
  have hn : 0 < n := by omega
  let r := block (n ^ 2) (pow_pos hn 2) (n ^ 2)
  let p₀ := Partition.edge (reciprocal_pos (k := n ^ 2 + n ^ 2) (by positivity))
  let p₁ := Partition.edge hnb
  let q := p₀.append (r.append (p₁.append tail))
  refine ⟨q, ?_, ?_⟩
  · intro x hx
    rw [Partition.nodes_step, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact q.left_mem
    · simp only [q, Partition.mem_append]
      exact Or.inr (Or.inr (Or.inr hx))
  · have hr := r.abs_cosine_le_exp angle fun t ht =>
      abs_angle_le_quarter (ht.2.trans (reciprocal_sq_le h16))
    have hcoeff : 0 < 2 / Real.pi ^ 2 := by positivity
    have hr' : |r.cosine angle| ≤ Real.exp (-(n : ℝ) / Real.pi ^ 2) := hr.trans
      (Real.exp_le_exp.mpr (by
        have h := mul_nonneg hcoeff.le (sub_nonneg.mpr (square_block_energy n hn))
        have he : -(n : ℝ) / Real.pi ^ 2 = -(2 / Real.pi ^ 2) * ((n : ℝ) / 2) := by ring
        rw [he]
        linarith))
    have htail := (p₁.append tail).abs_cosine_le_one angle
    change |(p₀.append (r.append (p₁.append tail))).cosine angle| ≤ _
    rw [Partition.cosine_append, Partition.cosine_append, abs_mul, abs_mul]
    calc
      _ ≤ 1 * (|r.cosine angle| * |(p₁.append tail).cosine angle|) :=
        mul_le_mul_of_nonneg_right (p₀.abs_cosine_le_one angle) (by positivity)
      _ ≤ |r.cosine angle| := by
        simpa using mul_le_of_le_one_right (abs_nonneg (r.cosine angle)) htail
      _ ≤ _ := hr'

/-- Above every base partition, a reciprocal block makes the monitoring product small. -/
theorem exists_cosine_near_zero {z : ℝ} (hz : 0 < z)
    (p : Partition 0 z) {ε : ℝ} (hε : 0 < ε) :
    ∃ q, p ≤ q ∧ |q.cosine angle| < ε := by
  cases p with
  | point => exact (lt_irrefl _ hz).elim
  | @step _ b _ hb tail =>
    have htend : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ) / Real.pi ^ 2))
        atTop (𝓝 0) := by
      have hc : -(1 / Real.pi ^ 2) < 0 := by
        exact neg_neg_of_pos (by positivity)
      apply Real.tendsto_exp_atBot.comp
      convert (tendsto_const_mul_atBot_of_neg hc).mpr tendsto_natCast_atTop_atTop using 1
      ext n
      ring
    obtain ⟨m, hm⟩ := eventually_atTop.mp (htend.eventually_lt_const hε)
    obtain ⟨n, hmn, h16, hnb⟩ := exists_square_reciprocal_lt hb m
    obtain ⟨q, hq, he⟩ := exists_cosine_reciprocal_bound hb tail h16 hnb
    exact ⟨q, hq, he.trans_lt (hm n hmn)⟩

end PassiveProjectionProducts
