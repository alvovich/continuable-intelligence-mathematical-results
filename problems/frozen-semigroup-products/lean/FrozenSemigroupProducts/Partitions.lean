import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Filter Topology

namespace FrozenSemigroupProducts

inductive Partition : ℝ → ℝ → Type
  | point (a : ℝ) : Partition a a
  | step {a b c : ℝ} (h : a < b) (tail : Partition b c) : Partition a c

namespace Partition

noncomputable def nodes {a b : ℝ} (p : Partition a b) : List ℝ :=
  Partition.rec (motive := fun _ _ _ => List ℝ)
    (fun x => [x]) (fun {x _ _} _ _ nodes => x :: nodes) p

noncomputable def append {a b c : ℝ} (p : Partition a b) (q : Partition b c) : Partition a c :=
  Partition.rec (motive := fun x y _ => Partition y c → Partition x c)
    (fun _ q => q) (fun h _ append q => .step h (append q)) p q

@[simp]
theorem nodes_point (a : ℝ) : (point a).nodes = [a] := rfl

@[simp]
theorem nodes_step {a b c : ℝ} (h : a < b) (p : Partition b c) :
    (step h p).nodes = a :: p.nodes := rfl

@[simp]
theorem append_point {a b : ℝ} (q : Partition a b) : (point a).append q = q := rfl

@[simp]
theorem append_step {a b c d : ℝ} (h : a < b) (p : Partition b c) (q : Partition c d) :
    (step h p).append q = step h (p.append q) := rfl

def edge {a b : ℝ} (h : a < b) : Partition a b := .step h (.point b)

theorem left_mem {a b : ℝ} (p : Partition a b) : a ∈ p.nodes := by
  cases p <;> simp

theorem right_mem {a b : ℝ} (p : Partition a b) : b ∈ p.nodes := by
  induction p with
  | point => simp
  | step h tail ih => exact List.mem_cons_of_mem _ ih

theorem mem_append {a b c : ℝ} (p : Partition a b) (q : Partition b c) (x : ℝ) :
    x ∈ (p.append q).nodes ↔ x ∈ p.nodes ∨ x ∈ q.nodes := by
  induction p with
  | point a =>
    simp only [append_point, nodes_point, List.mem_singleton]
    constructor
    · exact Or.inr
    · rintro (rfl | h)
      · exact q.left_mem
      · exact h
  | step h tail ih =>
    simp only [append_step, nodes_step, List.mem_cons, ih]
    tauto

theorem le_right {a b : ℝ} (p : Partition a b) : a ≤ b := by
  induction p with
  | point => exact le_rfl
  | step h tail ih => exact h.le.trans ih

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

/-- Both endpoint rules use the same argument. -/
def tag (right : Bool) (a b : ℝ) : ℝ := if right then b else a

lemma tag_mem_Icc (right : Bool) {a b : ℝ} (hab : a ≤ b) : tag right a b ∈ Set.Icc a b := by
  cases right <;> simp [tag, hab]

noncomputable def taggedSum (right : Bool) (f : ℝ → ℝ) {a b : ℝ}
    (p : Partition a b) : ℝ :=
  Partition.rec (motive := fun _ _ _ => ℝ) (fun _ => 0)
    (fun {x y _} _ _ sum => (y - x) * f (tag right x y) + sum) p

@[simp]
lemma taggedSum_point (right : Bool) (f : ℝ → ℝ) (a : ℝ) :
    (point a).taggedSum right f = 0 := rfl

@[simp]
lemma taggedSum_step (right : Bool) (f : ℝ → ℝ) {a b c : ℝ}
    (h : a < b) (p : Partition b c) :
    (step h p).taggedSum right f = (b - a) * f (tag right a b) + p.taggedSum right f := rfl

def SmallMesh (δ : ℝ) {a b : ℝ} (p : Partition a b) : Prop :=
  Partition.rec (motive := fun _ _ _ => Prop) (fun _ => True)
    (fun {x y _} _ _ small => y - x < δ ∧ small) p

lemma smallMesh_append {δ a b c : ℝ} (p : Partition a b) (q : Partition b c)
    (hp : p.SmallMesh δ) (hq : q.SmallMesh δ) : (p.append q).SmallMesh δ := by
  induction p with
  | point => exact hq
  | step h tail ih => exact ⟨hp.1, ih q hp.2 hq⟩

lemma exists_edge_smallMesh {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ p : Partition a b, p.SmallMesh δ := by
  have bound (n : ℕ) (x y : ℝ) (hxy : x < y) (h : y - x < 2 ^ n * δ) :
      ∃ p : Partition x y, p.SmallMesh δ := by
    induction n generalizing x y with
    | zero => exact ⟨edge hxy, by simpa [edge, SmallMesh] using h⟩
    | succ n ih =>
      let z := (x + y) / 2
      have hz1 : x < z := by dsimp [z]; linarith
      have hz2 : z < y := by dsimp [z]; linarith
      rw [pow_succ] at h
      obtain ⟨p, hp⟩ := ih x z hz1 (by dsimp [z]; linarith)
      obtain ⟨q, hq⟩ := ih z y hz2 (by dsimp [z]; linarith)
      exact ⟨p.append q, smallMesh_append p q hp hq⟩
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop
      ((b - a) / δ))
  exact bound n a b hab ((div_lt_iff₀ hδ).mp (hn n le_rfl))

lemma exists_node_between_of_smallMesh {δ a b : ℝ} {p : Partition a b}
    (hp : p.SmallMesh δ) {u v : ℝ} (hu : a ≤ u) (huv : u < v)
    (hv : v ≤ b) (hδ : δ ≤ v - u) :
    ∃ x ∈ p.nodes, u < x ∧ x < v := by
  induction p with
  | point => exact (not_lt_of_ge (hv.trans hu) huv).elim
  | @step a c b h tail ih =>
    by_cases hc : u < c
    · have hcv : c < v := by
        by_contra! h'
        exact (not_lt_of_ge (show δ ≤ c - a by linarith)) hp.1
      exact ⟨c, List.mem_cons_of_mem _ tail.left_mem, hc, hcv⟩
    · obtain ⟨x, hx, hux, hxv⟩ := ih hp.2 (le_of_not_gt hc) hv
      exact ⟨x, List.mem_cons_of_mem _ hx, hux, hxv⟩

lemma smallMesh_of_between {δ a b : ℝ} {p : Partition a b}
    (hp : ∀ u v, a ≤ u → u < v → v ≤ b → δ ≤ v - u →
      ∃ x ∈ p.nodes, u < x ∧ x < v) : p.SmallMesh δ := by
  induction p with
  | point => trivial
  | @step a c b h tail ih =>
    constructor
    · by_contra! hn
      obtain ⟨x, hx, hax, hxc⟩ := hp a c le_rfl h tail.le_right hn
      change x ∈ a :: tail.nodes at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact lt_irrefl _ hax
      · exact (not_lt_of_ge (tail.mem_nodes_Icc hx).1) hxc
    · apply ih
      intro u v hu huv hv hδ
      obtain ⟨x, hx, hux, hxv⟩ := hp u v (h.le.trans hu) huv hv hδ
      change x ∈ a :: tail.nodes at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ((not_lt_of_ge (h.le.trans hu)) hux).elim
      · exact ⟨x, hx, hux, hxv⟩

lemma smallMesh_mono {δ a b : ℝ} {p q : Partition a b} (hp : p.SmallMesh δ) (h : p ≤ q) :
    q.SmallMesh δ := by
  apply smallMesh_of_between
  intro u v hu huv hv hδ
  obtain ⟨x, hx, hux, hxv⟩ := exists_node_between_of_smallMesh hp hu huv hv hδ
  exact ⟨x, h x hx, hux, hxv⟩

lemma eventually_smallMesh {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∀ᶠ p : Partition a b in atTop, p.SmallMesh δ := by
  let : Fact (a ≤ b) := ⟨hab.le⟩
  obtain ⟨p, hp⟩ := exists_edge_smallMesh hab hδ
  exact eventually_atTop.mpr ⟨p, fun _ h => smallMesh_mono hp h⟩

/-- A quantitative tagged-sum estimate for any partition with the given mesh. -/
lemma taggedSum_error (right : Bool) {a b δ ε : ℝ} {p : Partition a b}
    (hp : p.SmallMesh δ) (f : ℝ → ℝ) (hcont : Continuous f)
    (hf : ∀ x y : ℝ, |x - y| < δ → |f x - f y| ≤ ε) :
    |p.taggedSum right f - ∫ u in a..b, f u| ≤ (b - a) * ε := by
  induction p with
  | point => simp
  | @step a c b h tail ih =>
    have hp' : c - a < δ ∧ tail.SmallMesh δ := hp
    have he : |(c - a) * f (tag right a c) - ∫ u in a..c, f u| ≤ (c - a) * ε := by
      let g : ℝ → ℝ := fun u => f (tag right a c) - f u
      have hg : Continuous g := continuous_const.sub hcont
      have hformula : (∫ u in a..c, g u) = (c - a) * f (tag right a c) -
          ∫ u in a..c, f u := by
        rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable a c)
          (hcont.intervalIntegrable a c), intervalIntegral.integral_const]
        rfl
      rw [← hformula]
      rw [← Real.norm_eq_abs, mul_comm (c - a) ε, ← abs_of_nonneg (sub_nonneg.mpr h.le)]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro u hu
      rw [Set.uIoc_of_le h.le] at hu
      have htag := tag_mem_Icc right h.le
      change |f (tag right a c) - f u| ≤ ε
      apply hf
      exact (abs_le.mpr ⟨by linarith [htag.1, hu.2], by linarith [htag.2, hu.1]⟩).trans_lt hp'.1
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a c) (hcont.intervalIntegrable c b), taggedSum_step]
    have ht := ih hp'.2
    calc
      _ = |((c - a) * f (tag right a c) - ∫ u in a..c, f u) +
          (tail.taggedSum right f - ∫ u in c..b, f u)| := by
        congr 1
        ring
      _ ≤ _ := (abs_add_le _ _).trans ((add_le_add he ht).trans_eq (by ring))

end Partition
end FrozenSemigroupProducts
