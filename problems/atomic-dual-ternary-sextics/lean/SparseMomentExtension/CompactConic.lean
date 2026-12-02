import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Convex.Cone.Dual

/-!
# Closed conic hulls of compact normalized generating sets
-/

open Set Filter Function Module
open scoped Topology

namespace SparseMomentExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem fixed_length_convex_combinations (s : Set E) (hs : s.Nonempty) :
    convexHull ℝ s =
      (fun p : (Fin (finrank ℝ E + 1) → ℝ) × (Fin (finrank ℝ E + 1) → E) ↦
        ∑ i, p.1 i • p.2 i) '' (stdSimplex ℝ _ ×ˢ {z | ∀ i, z i ∈ s}) := by
  classical
  let N := finrank ℝ E + 1
  obtain ⟨base, hbase⟩ := hs
  ext x
  constructor
  · intro hx
    obtain ⟨I, hI, z, w, hz, hInd, hw, hsum, hmass⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hc : Fintype.card I ≤ N :=
      hInd.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    let embed : I ↪ Fin N := (Fintype.equivFin I).toEmbedding.trans
      ⟨Fin.castLE hc, Fin.castLE_injective hc⟩
    let w' := extend embed w (fun _ ↦ 0)
    let z' := extend embed z (fun _ ↦ base)
    have hwe (i : I) : w' (embed i) = w i := embed.injective.extend_apply w _ i
    have hze (i : I) : z' (embed i) = z i := embed.injective.extend_apply z _ i
    have hw0 (j : Fin N) (hj : ¬∃ i, embed i = j) : w' j = 0 :=
      extend_apply' w _ j hj
    have hsum' : (∑ j, w' j) = ∑ i, w i := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.map embed) (Finset.subset_univ _) (f := w') (by
        intro j _ hj
        exact hw0 j (by simpa using hj))]
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl (fun i _ ↦ hwe i)
    have hweighted : (∑ j, w' j • z' j) = ∑ i, w i • z i := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.map embed) (Finset.subset_univ _)
        (f := fun j ↦ w' j • z' j) (by
          intro j _ hj
          rw [hw0 j (by simpa using hj), zero_smul])]
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl (fun i _ ↦ by rw [hwe, hze])
    refine ⟨⟨w', z'⟩, ⟨⟨?_, hsum'.trans hsum⟩, ?_⟩, hweighted.trans hmass⟩
    · intro j
      change 0 ≤ w' j
      by_cases h : ∃ i, embed i = j
      · obtain ⟨i, rfl⟩ := h
        rw [hwe]
        exact (hw i).le
      · rw [hw0 j h]
    · intro j
      change z' j ∈ s
      by_cases h : ∃ i, embed i = j
      · obtain ⟨i, rfl⟩ := h
        rw [hze]
        exact hz (Set.mem_range_self i)
      · rw [show z' j = base from extend_apply' z _ j h]
        exact hbase
  · rintro ⟨⟨w, z⟩, ⟨⟨hw, hsum⟩, hz⟩, rfl⟩
    exact (convex_convexHull ℝ s).sum_mem (fun i _ ↦ hw i) hsum
      (fun i _ ↦ subset_convexHull ℝ s (hz i))

private theorem compact_convexHull_of_compact (s : Set E)
    (hs : IsCompact s) (hn : s.Nonempty) : IsCompact (convexHull ℝ s) := by
  rw [fixed_length_convex_combinations s hn]
  exact ((isCompact_stdSimplex ℝ _).prod (isCompact_pi_infinite (fun _ ↦ hs))).image
    (by fun_prop)

omit [FiniteDimensional ℝ E] in
/-- The conic hull consists of nonnegative multiples of convex combinations. -/
theorem mem_conic_iff_scaling_convexHull (s : Set E) (hn : s.Nonempty) {v : E} :
    v ∈ PointedCone.hull ℝ s ↔
      ∃ (c : ℝ) (z : E), 0 ≤ c ∧ z ∈ convexHull ℝ s ∧ c • z = v := by
  classical
  constructor
  · intro hv
    obtain ⟨r, hrs, hrn, hr⟩ := PointedCone.mem_hull_set.mp hv
    let c := ∑ i ∈ r.support, r i
    have hc : 0 ≤ c := Finset.sum_nonneg (fun i _ ↦ hrn i)
    by_cases h0 : c = 0
    · obtain ⟨base, hbase⟩ := hn
      have hn' (i : E) (hi : i ∈ r.support) : r i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hrn i)).mp h0 i hi
      have hz : v = 0 := by
        rw [← hr]
        exact Finset.sum_eq_zero (fun i hi ↦ by simp [hn' i hi])
      exact ⟨0, base, le_rfl, subset_convexHull ℝ s hbase, by simp [hz]⟩
    · let z := ∑ i ∈ r.support, (c⁻¹ * r i) • i
      have hsum : (∑ i ∈ r.support, c⁻¹ * r i) = 1 := by
        rw [← Finset.mul_sum, show (∑ i ∈ r.support, r i) = c from rfl, inv_mul_cancel₀ h0]
      have hz : z ∈ convexHull ℝ s :=
        (convex_convexHull ℝ s).sum_mem (fun i _ ↦ mul_nonneg (inv_nonneg.mpr hc) (hrn i))
          hsum (fun i hi ↦ subset_convexHull ℝ s (hrs hi))
      refine ⟨c, z, hc, hz, ?_⟩
      dsimp [z]
      rw [Finset.smul_sum]
      calc
        _ = r.sum (fun i w ↦ w • i) := by
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
        _ = _ := hr
  · rintro ⟨c, z, hc, hz, rfl⟩
    let K := PointedCone.hull ℝ s
    exact K.smul_mem hc ((convexHull_min PointedCone.subset_hull K.convex) hz)

/-- The full positive conic hull of a compact set on the affine slice f=1 is closed. -/
theorem isClosed_hull_of_compact_normalized (s : Set E) (hs : IsCompact s) (hn : s.Nonempty)
    (f : E →L[ℝ] ℝ) (hunit : ∀ x ∈ s, f x = 1) :
    IsClosed (PointedCone.hull ℝ s : Set E) := by
  let K : Set E := PointedCone.hull ℝ s
  let C := convexHull ℝ s
  have hC : IsCompact C := compact_convexHull_of_compact s hs hn
  have hf (x : E) (hx : x ∈ C) : f x = 1 := by
    have hc : Convex ℝ {y : E | f y = 1} := by
      intro y hy z hz p q _ _ hpq
      change f (p • y + q • z) = 1
      simp only [map_add, map_smul, smul_eq_mul, show f y = 1 from hy,
        show f z = 1 from hz, mul_one]
      exact hpq
    exact convexHull_min hunit hc hx
  apply closure_subset_iff_isClosed.mp
  intro x hx
  obtain ⟨y, hy, hyt⟩ := mem_closure_iff_seq_limit.mp hx
  have he (n : ℕ) := (mem_conic_iff_scaling_convexHull s hn).mp (hy n)
  choose c z hc hz hcz using he
  have heq (n : ℕ) : f (y n) = c n := by rw [← hcz n, map_smul, smul_eq_mul, hf _ (hz n), mul_one]
  let B := |f x| + 1
  have hb : f x < B := by dsimp [B]; linarith [le_abs_self (f x)]
  have ht : Tendsto (fun n ↦ f (y n)) atTop (𝓝 (f x)) := (f.continuous.tendsto x).comp hyt
  let A := (fun p : ℝ × E ↦ p.1 • p.2) '' (Icc 0 B ×ˢ C)
  have hA : IsCompact A := (isCompact_Icc.prod hC).image (by fun_prop)
  have hya : ∀ᶠ n in atTop, y n ∈ A := by
    filter_upwards [ht.eventually_lt_const hb] with n hlt
    exact ⟨⟨c n, z n⟩, ⟨⟨hc n, (heq n ▸ hlt).le⟩, hz n⟩, hcz n⟩
  obtain ⟨⟨c₀, z₀⟩, ⟨hc₀, hz₀⟩, h⟩ := hA.isClosed.mem_of_tendsto hyt hya
  exact (mem_conic_iff_scaling_convexHull s hn).mpr ⟨c₀, z₀, hc₀.1, hz₀, h⟩

end SparseMomentExtension
