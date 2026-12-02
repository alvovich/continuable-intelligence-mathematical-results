import VicinalCapacity.Witnesses
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Lattice.Fold

namespace VicinalCapacity

open Function

variable {d n : ℕ}

abbrev Vertex {ι : Type*} (length : ι → ℕ) := Σ i, Fin (length i)

def Vicinal {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  ∀ w, G.Adj u w → w = v ∨ G.Adj v w

def OrderedChains {ι : Type*} {length : ι → ℕ} (G : SimpleGraph (Vertex length)) : Prop :=
  ∀ i (p q : Fin (length i)), p ≤ q → Vicinal G ⟨i, p⟩ ⟨i, q⟩

def Prefix {ι : Type*} {length : ι → ℕ} (a : ι → Fin (n + 1)) : Set (Vertex length) :=
  {v | v.2.val < (a v.1).val}

def Valid {ι : Type*} {length : ι → ℕ} (G : SimpleGraph (Vertex length))
    (a : ι → Fin (n + 1)) : Prop :=
  (∀ i, (a i).val ≤ length i) ∧ G.IsIndepSet (Prefix a)

def Maximal {ι : Type*} {length : ι → ℕ} (G : SimpleGraph (Vertex length))
    (a : ι → Fin (n + 1)) : Prop :=
  Valid G a ∧ ∀ b, Valid G b → a ≤ b → a = b

def OnePrefix {ι : Type*} {length : ι → ℕ} (i : ι) (k : ℕ) : Set (Vertex length) :=
  {v | v.1 = i ∧ v.2.val < k}

def Alone {ι : Type*} {length : ι → ℕ} (G : SimpleGraph (Vertex length)) (i : ι) (k : ℕ) : Prop :=
  k ≤ length i ∧ G.IsIndepSet (OnePrefix i k)

def Compatible {ι : Type*} {length : ι → ℕ} (G : SimpleGraph (Vertex length))
    (i j : ι) (k l : ℕ) : Prop :=
  ∀ u ∈ OnePrefix i k, ∀ v ∈ OnePrefix j l, ¬G.Adj u v

theorem compatible_swap {ι : Type*} {length : ι → ℕ} {G : SimpleGraph (Vertex length)}
    {i j : ι} {k l : ℕ} (h : Compatible G i j k l) : Compatible G j i l k :=
  fun _ hv _ hu hadj => h _ hu _ hv hadj.symm

theorem valid_iff {ι : Type*} {length : ι → ℕ} {G : SimpleGraph (Vertex length)}
    {a : ι → Fin (n + 1)} :
    Valid G a ↔ (∀ i, Alone G i (a i).val) ∧
      ∀ i j, i ≠ j → Compatible G i j (a i).val (a j).val := by
  constructor
  · rintro ⟨hlen, hind⟩
    refine ⟨fun i => ⟨hlen i, hind.mono ?_⟩, ?_⟩
    · rintro v ⟨h, hv⟩
      exact (show v.2.val < (a v.1).val from by simpa only [h] using hv)
    · rintro i j hij u ⟨hui, hu⟩ v ⟨hvj, hv⟩
      have hne : u ≠ v := fun h => hij (hui.symm.trans ((congrArg Sigma.fst h).trans hvj))
      apply hind ?_ ?_ hne
      · change u.2.val < (a u.1).val
        simpa only [hui] using hu
      · change v.2.val < (a v.1).val
        simpa only [hvj] using hv
  · rintro ⟨ha, hc⟩
    refine ⟨fun i => (ha i).1, ?_⟩
    intro u hu v hv huv
    by_cases h : u.1 = v.1
    · exact (ha u.1).2 ⟨rfl, hu⟩ ⟨h.symm, h.symm ▸ hv⟩ huv
    · exact hc u.1 v.1 h u ⟨rfl, hu⟩ v ⟨rfl, hv⟩

theorem alone_mono {ι : Type*} {length : ι → ℕ} {G : SimpleGraph (Vertex length)}
    {i : ι} {k l : ℕ} (h : Alone G i l) (hkl : k ≤ l) : Alone G i k :=
  ⟨hkl.trans h.1, h.2.mono (show OnePrefix i k ⊆ OnePrefix i l from
    fun _ hv => ⟨hv.1, hv.2.trans_le hkl⟩)⟩

theorem compatible_mono {ι : Type*} {length : ι → ℕ} {G : SimpleGraph (Vertex length)}
    {i j : ι} {k k' l l' : ℕ} (h : Compatible G i j k' l')
    (hk : k ≤ k') (hl : l ≤ l') : Compatible G i j k l :=
  fun _ hu _ hv => h _ ⟨hu.1, hu.2.trans_le hk⟩ _ ⟨hv.1, hv.2.trans_le hl⟩

noncomputable def unary {ι : Type*} {length : ι → ℕ} (G : SimpleGraph (Vertex length))
    (i : ι) (n : ℕ) : Fin (n + 1) := by
  classical
  exact ⟨Nat.findGreatest (Alone G i) n, Nat.lt_succ_of_le (Nat.findGreatest_le _)⟩

theorem unary_spec {ι : Type*} {length : ι → ℕ} (G : SimpleGraph (Vertex length))
    (i : ι) (n : ℕ) : Alone G i (unary G i n).val := by
  classical
  change Alone G i (Nat.findGreatest (Alone G i) n)
  apply Nat.findGreatest_spec (Nat.zero_le n)
  exact ⟨Nat.zero_le _, fun _ hv => False.elim (Nat.not_lt_zero _ hv.2)⟩

theorem le_unary {ι : Type*} {length : ι → ℕ} {G : SimpleGraph (Vertex length)}
    {i : ι} {k : Fin (n + 1)} (hk : Alone G i k.val) : k ≤ unary G i n := by
  classical
  exact Nat.le_findGreatest (Nat.le_of_lt_succ k.isLt) hk

noncomputable def rule {ι : Type*} {length : ι → ℕ} (G : SimpleGraph (Vertex length))
    (i j : ι) (x : Fin (n + 1)) : Fin (n + 1) := by
  classical
  exact if i = j then unary G i n else
    ⟨Nat.findGreatest (fun k => Compatible G i j k x.val) (unary G i n).val,
      (Nat.findGreatest_le _).trans_lt (unary G i n).isLt⟩

theorem rule_self {ι : Type*} {length : ι → ℕ} (G : SimpleGraph (Vertex length))
    (i : ι) (x : Fin (n + 1)) : rule G i i x = unary G i n := by simp [rule]

theorem rule_le_unary {ι : Type*} {length : ι → ℕ} (G : SimpleGraph (Vertex length))
    (i j : ι) (x : Fin (n + 1)) : rule G i j x ≤ unary G i n := by
  classical
  by_cases h : i = j
  · subst j
    rw [rule_self]
  · simp only [rule, h, if_false, Fin.le_def]
    exact Nat.findGreatest_le _

theorem rule_compatible {ι : Type*} {length : ι → ℕ} (G : SimpleGraph (Vertex length))
    {i j : ι} (h : i ≠ j) (x : Fin (n + 1)) :
    Compatible G i j (rule G i j x).val x.val := by
  classical
  simp only [rule, h, if_false]
  exact Nat.findGreatest_spec (P := fun k => Compatible G i j k x.val)
    (Nat.zero_le _) (fun _ hu => False.elim (Nat.not_lt_zero _ hu.2))

theorem valid_le_rule {ι : Type*} {length : ι → ℕ} {G : SimpleGraph (Vertex length)}
    {a : ι → Fin (n + 1)} (ha : Valid G a) (i j : ι) :
    a i ≤ rule G i j (a j) := by
  classical
  obtain ⟨hu, hp⟩ := valid_iff.mp ha
  by_cases h : i = j
  · subst j
    rw [rule_self]
    exact le_unary (hu i)
  · simp only [rule, h, if_false, Fin.le_def]
    exact Nat.le_findGreatest (le_unary (hu i)) (hp i j h)

theorem maximal_has_tight_witness {ι : Type*} {length : ι → ℕ} {G : SimpleGraph (Vertex length)}
    {a : ι → Fin (n + 1)} (ha : Maximal G a) (i : ι) :
    ∃ j, a i = rule G i j (a j) := by
  classical
  by_contra h
  have ht (j : ι) : a i < rule G i j (a j) :=
    lt_of_le_of_ne (valid_le_rule ha.1 i j) fun hj => h ⟨j, hj⟩
  let x : Fin (n + 1) := ⟨(a i).val + 1, Nat.lt_of_le_of_lt (ht i) (rule G i i (a i)).isLt⟩
  have hx (j : ι) : x ≤ rule G i j (a j) := ht j
  let b := Function.update a i x
  have hai : a ≤ b := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa [b] using (show a i ≤ x from Nat.le_succ _)
    · rw [show b j = a j by simp [b, hj]]
  have hb : Valid G b := by
    obtain ⟨hu, hp⟩ := valid_iff.mp ha.1
    rw [valid_iff]
    refine ⟨fun j => ?_, fun j k hjk => ?_⟩
    · by_cases hj : j = i
      · subst j
        simpa only [b, update_self] using
          alone_mono (unary_spec G i n) ((hx i).trans (rule_le_unary G i i (a i)))
      · simpa only [b, update_of_ne hj] using hu j
    · by_cases hj : j = i
      · subst j
        simpa only [b, update_self, update_of_ne hjk.symm] using
          compatible_mono (rule_compatible G hjk (a k)) (hx k) le_rfl
      · by_cases hk : k = i
        · subst k
          apply compatible_swap
          simpa only [b, update_self, update_of_ne hj] using
            compatible_mono (rule_compatible G (Ne.symm hj) (a j)) (hx j) le_rfl
        · simpa only [b, update_of_ne hj, update_of_ne hk] using hp j k hjk
  have he := congrFun (ha.2 b hb hai) i
  have hne : a i ≠ x := fun he => Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg Fin.val he)
  exact hne (by simpa only [b, update_self] using he)

abbrev Cap {ι : Type*} {length : ι → ℕ} (G : SimpleGraph (Vertex length)) (n : ℕ) :=
  {a : ι → Fin (n + 1) // Maximal G a}

noncomputable instance capFintype {ι : Type*} [Finite ι] {length : ι → ℕ}
    (G : SimpleGraph (Vertex length))
    (n : ℕ) : Fintype (Cap G n) := Fintype.ofFinite _

theorem capacity_count_upper {length : Index d → ℕ} (G : SimpleGraph (Vertex length))
    (n : ℕ) : Fintype.card (Cap G n) ≤ d ^ d * (n + 1) ^ (d / 2) := by
  classical
  choose next hnext using fun (a : Cap G n) i => maximal_has_tight_witness a.2 i
  exact witness_code_bound Subtype.val Subtype.val_injective next (rule G)
    (fun i => unary G i n) (rule_self G) hnext

end VicinalCapacity
