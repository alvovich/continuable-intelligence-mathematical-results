import VicinalCapacity.Normalization
import VicinalCapacity.HalfGraphs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace VicinalCapacity

open Relation

variable {ι : Type*} [DecidableEq ι] {length : ι → ℕ}

theorem jump_inter_card {G : SimpleGraph (Vertex length)} {X Y : Finset (Vertex length)}
    (h : Jump G X Y) : (X ∩ Y).card + 1 = X.card := by
  obtain ⟨_, _, u, hu, v, hv, rfl⟩ := h
  have he : X ∩ insert v (X.erase u) = X.erase u := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hz, rfl | h⟩
      · exact False.elim (hv hz)
      · exact h
    · intro h
      exact ⟨h.2, Or.inr h⟩
  rw [he, Finset.card_erase_add_one hu]

theorem box_connected {G : SimpleGraph (Vertex length)} {A X Y : Finset (Vertex length)}
    (hA : G.IsIndepSet (↑A : Set (Vertex length))) (hx : X ⊆ A) (hy : Y ⊆ A)
    (hcard : X.card = Y.card) : ReflTransGen (Jump G) X Y := by
  suffices h : ∀ m : ℕ, ∀ X' : Finset (Vertex length), (X' \ Y).card = m → X' ⊆ A →
      X'.card = Y.card → ReflTransGen (Jump G) X' Y from h _ X rfl hx hcard
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro U hm hu hc
    by_cases he : U = Y
    · exact he ▸ .refl
    · have hnUY : ¬U ⊆ Y := fun h => he (Finset.eq_of_subset_of_card_le h hc.ge)
      have hnYU : ¬Y ⊆ U := fun h => he (Finset.eq_of_subset_of_card_le h hc.le).symm
      obtain ⟨u, hut⟩ := Finset.sdiff_nonempty.mpr hnUY
      obtain ⟨v, hvt⟩ := Finset.sdiff_nonempty.mpr hnYU
      obtain ⟨hU, hY⟩ := Finset.mem_sdiff.mp hut
      obtain ⟨hV, hW⟩ := Finset.mem_sdiff.mp hvt
      let W := insert v (U.erase u)
      have hw : W ⊆ A := by
        intro x h
        rcases Finset.mem_insert.mp h with rfl | hx
        · exact hy hV
        · exact hu (Finset.mem_of_mem_erase hx)
      have hj : Jump G U W := ⟨hA.mono hu, hA.mono hw, u, hU, v, hW, rfl⟩
      have hl : (W \ Y).card < m := by
        rw [← hm, show W = insert v (U.erase u) from rfl,
          Finset.insert_sdiff_of_mem _ hV, Finset.erase_sdiff_comm]
        exact Finset.card_erase_lt_of_mem hut
      apply ReflTransGen.trans (b := W)
      · exact ReflTransGen.single hj
      · exact ih _ hl W rfl hw ((jump_card hj).trans hc)

def BoxesNear (k : ℕ) (A B : Finset (Vertex length)) : Prop :=
  k ≤ (A ∩ B).card + 1

theorem boxes_near_iff {G : SimpleGraph (Vertex length)} {k : ℕ}
    {A B : Finset (Vertex length)} (hA : G.IsIndepSet (↑A : Set (Vertex length)))
    (hB : G.IsIndepSet (↑B : Set (Vertex length))) (hka : k ≤ A.card) (hkb : k ≤ B.card) :
    BoxesNear k A B ↔ ∃ X ⊆ A, ∃ Y ⊆ B,
      X.card = k ∧ Y.card = k ∧ (X = Y ∨ Jump G X Y) := by
  constructor
  · intro h
    by_cases hs : k ≤ (A ∩ B).card
    · obtain ⟨Z, hZ, hcard⟩ := Finset.exists_subset_card_eq hs
      exact ⟨Z, hZ.trans Finset.inter_subset_left, Z, hZ.trans Finset.inter_subset_right,
        hcard, hcard, Or.inl rfl⟩
    · unfold BoxesNear at h
      let Z := A ∩ B
      have hz : Z.card + 1 = k := by change k ≤ Z.card + 1 at h; change ¬ k ≤ Z.card at hs; omega
      obtain ⟨u, hu⟩ := Finset.sdiff_nonempty_of_card_lt_card (show Z.card < A.card by omega)
      obtain ⟨v, hv⟩ := Finset.sdiff_nonempty_of_card_lt_card (show Z.card < B.card by omega)
      obtain ⟨hua, huz⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨hvb, hvz⟩ := Finset.mem_sdiff.mp hv
      have hne : u ≠ v := fun he => huz (Finset.mem_inter.mpr ⟨hua, he.symm ▸ hvb⟩)
      have ha : insert u Z ⊆ A := Finset.insert_subset hua Finset.inter_subset_left
      have hb : insert v Z ⊆ B := Finset.insert_subset hvb Finset.inter_subset_right
      refine ⟨insert u Z, ha, insert v Z, hb, ?_, ?_, Or.inr ?_⟩
      · rw [Finset.card_insert_of_notMem huz, hz]
      · rw [Finset.card_insert_of_notMem hvz, hz]
      · refine ⟨hA.mono ha, hB.mono hb, u, Finset.mem_insert_self _ _, v, ?_, ?_⟩
        · intro hm
          exact (Finset.mem_insert.mp hm).elim (Ne.symm hne) hvz
        · rw [Finset.erase_insert huz]
  · rintro ⟨X, hx, Y, hy, hX, _, he | hj⟩
    · subst Y
      have hc := Finset.card_le_card (Finset.subset_inter hx hy)
      unfold BoxesNear
      omega
    · have hc := Finset.card_le_card (Finset.inter_subset_inter hx hy)
      have hjc := jump_inter_card hj
      unfold BoxesNear
      omega


section PrefixBoxes

open scoped BigOperators

variable [Fintype ι] {n : ℕ}

def prefixFinset (a : ι → Fin (n + 1)) : Finset (Vertex length) :=
  Finset.univ.sigma fun i => Finset.univ.filter (fun p : Fin (length i) => p.val < (a i).val)

omit [DecidableEq ι] in
@[simp]
theorem mem_prefixFinset (a : ι → Fin (n + 1)) (v : Vertex length) :
    v ∈ prefixFinset a ↔ v ∈ (Prefix a : Set (Vertex length)) := by
  simp [prefixFinset, Prefix]

omit [DecidableEq ι] in
theorem prefixFinset_indep {G : SimpleGraph (Vertex length)} {a : ι → Fin (n + 1)}
    (ha : Valid G a) :
    G.IsIndepSet (↑(prefixFinset (length := length) a) : Set (Vertex length)) := by
  intro v hv w hw hn
  exact ha.2 ((mem_prefixFinset a v).mp hv) ((mem_prefixFinset a w).mp hw) hn

theorem card_prefix_slice {M k : ℕ} (hk : k ≤ M) :
    (Finset.univ.filter (fun p : Fin M => p.val < k)).card = k := by
  by_cases h : k = M
  · subst k
    have he : Finset.univ.filter (fun p : Fin M => p.val < M) = Finset.univ := by
      ext v
      simp
    rw [he, Finset.card_univ, Fintype.card_fin]
  · let x : Fin M := ⟨k, lt_of_le_of_ne hk h⟩
    have he : Finset.univ.filter (fun p : Fin M => p.val < k) = Finset.Iio x := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      rfl
    rw [he, Fin.card_Iio]

omit [DecidableEq ι] in
theorem card_prefixFinset {a : ι → Fin (n + 1)} (ha : ∀ i, (a i).val ≤ length i) :
    (prefixFinset (length := length) a).card = total a := by
  rw [prefixFinset, Finset.card_sigma, total]
  exact Finset.sum_congr rfl fun i _ => card_prefix_slice (ha i)

theorem prefix_inter {a b : ι → Fin (n + 1)} :
    prefixFinset (length := length) a ∩ prefixFinset b =
      prefixFinset (fun i => min (a i) (b i)) := by
  ext v
  simp only [Finset.mem_inter, mem_prefixFinset, Prefix, Set.mem_ofPred_eq]
  change _ ↔ v.2.val < min (a v.1).val (b v.1).val
  exact lt_min_iff.symm

theorem card_prefix_inter {a b : ι → Fin (n + 1)} (ha : ∀ i, (a i).val ≤ length i) :
    (prefixFinset (length := length) a ∩ prefixFinset b).card = common a b := by
  rw [prefix_inter, card_prefixFinset]
  · rfl
  · intro i
    exact (min_le_left (a i).val (b i).val).trans (ha i)

theorem cap_boxes_near_iff {G : SimpleGraph (Vertex length)} {a b : Cap G n} {k : ℕ}
    (ha : k ≤ total a.1) (hb : k ≤ total b.1) :
    Near k a.1 b.1 ↔ ∃ X ⊆ prefixFinset a.1, ∃ Y ⊆ prefixFinset b.1,
      X.card = k ∧ Y.card = k ∧ (X = Y ∨ Jump G X Y) := by
  rw [← boxes_near_iff (prefixFinset_indep a.2.1) (prefixFinset_indep b.2.1)]
  · unfold Near BoxesNear
    rw [card_prefix_inter a.2.1.1]
  · rwa [card_prefixFinset a.2.1.1]
  · rwa [card_prefixFinset b.2.1.1]

theorem full_caps_jump_or_eq {G : SimpleGraph (Vertex length)} {a b : Cap G n} {k : ℕ}
    (ha : total a.1 = k) (hb : total b.1 = k) (hn : Near k a.1 b.1) :
    prefixFinset (length := length) a.1 = prefixFinset b.1 ∨
      Jump G (prefixFinset a.1) (prefixFinset b.1) := by
  obtain ⟨X, hx, Y, hy, hcX, hcY, hj⟩ := (cap_boxes_near_iff ha.ge hb.ge).mp hn
  have hX : X = prefixFinset a.1 :=
    Finset.eq_of_subset_of_card_le hx (by rw [card_prefixFinset a.2.1.1, ha, hcX])
  have hY : Y = prefixFinset b.1 :=
    Finset.eq_of_subset_of_card_le hy (by rw [card_prefixFinset b.2.1.1, hb, hcY])
  rwa [← hX, ← hY]

theorem half_full_caps_jump_connected {r L : ℕ} (hLn : L ≤ n)
    (a b : Cap (halfGraph r L) n) :
    ReflTransGen (Jump (halfGraph r L)) (prefixFinset a.1) (prefixFinset b.1) := by
  have route := half_cap_graph_connected hLn a b
  induction route with
  | refl => exact .refl
  | @tail x y hroute hstep ih =>
    rcases full_caps_jump_or_eq (half_cap_total hLn x) (half_cap_total hLn y) hstep with he | hj
    · exact he ▸ ih
    · exact ih.tail hj

end PrefixBoxes

end VicinalCapacity
