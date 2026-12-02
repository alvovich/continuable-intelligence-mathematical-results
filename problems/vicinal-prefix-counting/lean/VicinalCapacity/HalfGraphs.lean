import VicinalCapacity.Model
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Order.Interval.Finset.Nat

namespace VicinalCapacity

open Function Relation
open scoped BigOperators

variable {r L n : ℕ}

abbrev Side (r : ℕ) := Fin r × Bool
abbrev HalfVertex (r L : ℕ) := Vertex (fun _ : Side r => L)

def halfGraph (r L : ℕ) : SimpleGraph (HalfVertex r L) where
  Adj u v := u.1.1 = v.1.1 ∧ u.1.2 ≠ v.1.2 ∧ L ≤ u.2.val + v.2.val + 1
  symm.symm u v h := ⟨h.1.symm, Ne.symm h.2.1, by simpa [Nat.add_comm u.2.val] using h.2.2⟩
  loopless.irrefl u h := h.2.1 rfl

theorem halfGraph_ordered (r L : ℕ) : OrderedChains (halfGraph r L) := by
  intro i p q hpq w h
  exact Or.inr ⟨h.1, h.2.1, by
    have h' : p.val ≤ q.val := hpq
    change L ≤ q.val + w.2.val + 1
    have hp : L ≤ p.val + w.2.val + 1 := h.2.2
    omega⟩

def firstVertex (i : Side r) (hL : 0 < L) : HalfVertex r L := ⟨i, ⟨0, hL⟩⟩

theorem firstVertices_incomparable (hL : 2 ≤ L) {i j : Side r} (hij : i ≠ j) :
    ¬ Vicinal (halfGraph r L) (firstVertex i (by omega)) (firstVertex j (by omega)) := by
  intro h
  let w : HalfVertex r L := ⟨(i.1, !i.2), ⟨L - 1, by change L - 1 < L; omega⟩⟩
  have huw : (halfGraph r L).Adj (firstVertex i (by omega)) w := by
    refine ⟨rfl, ?_, ?_⟩
    · change i.2 ≠ !i.2
      cases i.2 <;> decide
    · change L ≤ 0 + (L - 1) + 1
      omega
  rcases h w huw with he | hjw
  · have he' : L - 1 = 0 := congrArg (fun v : HalfVertex r L => v.2.val) he
    omega
  · have hi₁ : j.1 = i.1 := hjw.1
    have hi₂ : j.2 = i.2 := by
      have hne : j.2 ≠ !i.2 := hjw.2.1
      revert hne
      cases i.2 <;> cases j.2 <;> decide
    exact hij (Prod.ext hi₁.symm hi₂.symm)

theorem chain_cover_lower {I : Type*} [Fintype I] (hL : 2 ≤ L)
    (chain : HalfVertex r L → I)
    (hchain : ∀ u v, chain u = chain v →
      Vicinal (halfGraph r L) u v ∨ Vicinal (halfGraph r L) v u) :
    2 * r ≤ Fintype.card I := by
  have hi : Injective (fun i : Side r => chain (firstVertex i (by omega))) := by
    intro i j he
    by_contra h
    rcases hchain _ _ he with hforward | hreverse
    · exact firstVertices_incomparable hL h hforward
    · exact firstVertices_incomparable hL (Ne.symm h) hreverse
  simpa [Nat.mul_comm r] using Fintype.card_le_of_injective _ hi

theorem halfGraph_exact_width (hL : 2 ≤ L) :
    IsLeast {d : ℕ | ∃ chain : HalfVertex r L → Fin d,
      ∀ u v, chain u = chain v →
        Vicinal (halfGraph r L) u v ∨ Vicinal (halfGraph r L) v u} (2 * r) := by
  have hcard : Fintype.card (Side r) = 2 * r := by simp [Nat.mul_comm r]
  let code : Side r ≃ Fin (2 * r) := Fintype.equivFinOfCardEq hcard
  refine ⟨⟨fun u => code u.1, ?_⟩, ?_⟩
  · rintro ⟨i, p⟩ ⟨j, q⟩ he
    have h := code.injective he
    change i = j at h
    subst j
    rcases le_total p q with hpq | hqp
    · exact Or.inl (halfGraph_ordered r L i p q hpq)
    · exact Or.inr (halfGraph_ordered r L i q p hqp)
  · rintro d ⟨chain, hchain⟩
    simpa using chain_cover_lower hL chain hchain

theorem halfGraph_order (r L : ℕ) :
    Fintype.card (HalfVertex r L) = 2 * r * L := by
  simp [Fintype.card_sigma, Fintype.card_prod, Nat.mul_comm r]

theorem half_valid_iff (a : Side r → Fin (n + 1)) :
    Valid (halfGraph r L) a ↔ ∀ i, (a (i, false)).val + (a (i, true)).val ≤ L := by
  constructor
  · rintro ⟨hlen, hi⟩ i
    by_contra! h
    have h₀ : 0 < (a (i, false)).val := by
      have : (a (i, true)).val ≤ L := hlen (i, true)
      omega
    have h₁ : 0 < (a (i, true)).val := by
      have : (a (i, false)).val ≤ L := hlen (i, false)
      omega
    let u : HalfVertex r L := ⟨(i, false), ⟨(a (i, false)).val - 1, by
      have : (a (i, false)).val ≤ L := hlen (i, false)
      change (a (i, false)).val - 1 < L
      omega⟩⟩
    let v : HalfVertex r L := ⟨(i, true), ⟨(a (i, true)).val - 1, by
      have : (a (i, true)).val ≤ L := hlen (i, true)
      change (a (i, true)).val - 1 < L
      omega⟩⟩
    have hu : u ∈ Prefix a := by change (a (i, false)).val - 1 < (a (i, false)).val; omega
    have hv : v ∈ Prefix a := by change (a (i, true)).val - 1 < (a (i, true)).val; omega
    have huv : u ≠ v := by
      intro h'
      have : false = true := congrArg (fun w : HalfVertex r L => w.1.2) h'
      cases this
    exact hi hu hv huv ⟨rfl, by change false ≠ true; decide, by
      change L ≤ ((a (i, false)).val - 1) + ((a (i, true)).val - 1) + 1
      omega⟩
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨i, b⟩
      change (a (i, b)).val ≤ L
      cases b <;> have hi := h i <;> omega
    · rintro ⟨⟨i, b⟩, p⟩ hp ⟨⟨j, c⟩, q⟩ hq _ ⟨hij, hbc, hadj⟩
      change i = j at hij
      subst j
      change p.val < (a (i, b)).val at hp
      change q.val < (a (i, c)).val at hq
      change L ≤ p.val + q.val + 1 at hadj
      change b ≠ c at hbc
      have hi := h i
      cases b <;> cases c
      · exact hbc rfl
      · omega
      · omega
      · exact hbc rfl

theorem half_maximal_iff (hLn : L ≤ n) (a : Side r → Fin (n + 1)) :
    Maximal (halfGraph r L) a ↔ ∀ i, (a (i, false)).val + (a (i, true)).val = L := by
  classical
  constructor
  · rintro ⟨ha, hm⟩ i
    have hi := (half_valid_iff a).mp ha i
    apply le_antisymm hi
    by_contra! hn
    let x : Fin (n + 1) := ⟨(a (i, false)).val + 1, by omega⟩
    let b := Function.update a (i, false) x
    have hb : Valid (halfGraph r L) b := (half_valid_iff b).mpr fun j => by
      by_cases hji : j = i
      · subst j
        have hn : (i, true) ≠ (i, false) := by simp
        simp only [b, update_self, update_of_ne hn]
        change (a (i, false)).val + 1 + (a (i, true)).val ≤ L
        omega
      · have h₀ : (j, false) ≠ (i, false) := fun he => hji (congrArg Prod.fst he)
        have h₁ : (j, true) ≠ (i, false) := by simp
        simpa only [b, update_of_ne h₀, update_of_ne h₁] using (half_valid_iff a).mp ha j
    have hab : a ≤ b := by
      intro j
      by_cases hj : j = (i, false)
      · subst j
        simpa only [b, update_self] using (show a (i, false) ≤ x from Nat.le_succ _)
      · rw [show b j = a j from update_of_ne hj x a]
    have he := congrArg Fin.val (congrFun (hm b hb hab) (i, false))
    simp only [b, update_self] at he
    change (a (i, false)).val = (a (i, false)).val + 1 at he
    omega
  · intro h
    refine ⟨(half_valid_iff a).mpr fun i => (h i).le, ?_⟩
    intro b hb hab
    funext j
    apply Fin.ext
    obtain ⟨i, c⟩ := j
    have hp : (a (i, false)).val ≤ (b (i, false)).val := hab (i, false)
    have hq : (a (i, true)).val ≤ (b (i, true)).val := hab (i, true)
    have h₁ := h i
    have h₂ := (half_valid_iff b).mp hb i
    cases c <;> omega

noncomputable def halfCapEquiv (hLn : L ≤ n) :
    (Fin r → Fin (L + 1)) ≃ Cap (halfGraph r L) n where
  toFun s := ⟨fun j => ⟨if j.2 then L - (s j.1).val else (s j.1).val, by
    split <;> have h := (s j.1).isLt <;> omega⟩, (half_maximal_iff hLn _).mpr fun i => by
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h := (s i).isLt
    omega⟩
  invFun a i := ⟨(a.1 (i, false)).val, by
    have h := (half_maximal_iff hLn a.1).mp a.2 i
    omega⟩
  left_inv s := by rfl
  right_inv a := by
    apply Subtype.ext
    funext j
    apply Fin.ext
    obtain ⟨i, b⟩ := j
    have h := (half_maximal_iff hLn a.1).mp a.2 i
    cases b
    · rfl
    · change L - (a.1 (i, false)).val = (a.1 (i, true)).val
      omega

theorem half_cap_count (hLn : L ≤ n) :
    Fintype.card (Cap (halfGraph r L) n) = (L + 1) ^ r := by
  rw [← Fintype.card_congr (halfCapEquiv hLn)]
  simp


def total {ι : Type*} [Fintype ι] (a : ι → Fin (n + 1)) : ℕ := ∑ i, (a i).val

def common {ι : Type*} [Fintype ι] (a b : ι → Fin (n + 1)) : ℕ :=
  ∑ i, min (a i).val (b i).val

def Near {ι : Type*} [Fintype ι] (k : ℕ) (a b : ι → Fin (n + 1)) : Prop :=
  k ≤ common a b + 1

theorem sum_sides (f : Side r → ℕ) :
    (∑ j, f j) = ∑ i : Fin r, (f (i, false) + f (i, true)) := by
  rw [Fintype.sum_prod_type]
  simp [add_comm]

theorem half_cap_total (hLn : L ≤ n) (a : Cap (halfGraph r L) n) :
    total a.1 = r * L := by
  rw [total, sum_sides]
  simp [(half_maximal_iff hLn a.1).mp a.2]

theorem half_cap_common (hLn : L ≤ n) (s t : Fin r → Fin (L + 1)) :
    common (halfCapEquiv hLn s).1 (halfCapEquiv hLn t).1 +
      ∑ i, (max (s i).val (t i).val - min (s i).val (t i).val) = r * L := by
  rw [common, sum_sides, ← Finset.sum_add_distrib]
  have term (i : Fin r) : min (s i).val (t i).val +
      min (L - (s i).val) (L - (t i).val) +
        (max (s i).val (t i).val - min (s i).val (t i).val) = L := by
    have hs := (s i).isLt
    have ht := (t i).isLt
    omega
  have eq :
      ∑ i : Fin r, (min (↑((halfCapEquiv hLn s).1 (i, false))) (↑((halfCapEquiv hLn t).1
          (i, false))) + min (↑((halfCapEquiv hLn s).1 (i, true))) (↑((halfCapEquiv hLn t).1
          (i, true))) + (max (s i).val (t i).val - min (s i).val (t i).val)) = ∑ _i : Fin r, L := by
    apply Finset.sum_congr rfl
    intro i _
    exact term i
  rw [eq]
  simp

theorem coordinate_grid_connected (s t : Fin r → Fin (L + 1)) :
    ReflTransGen (fun x y : Fin r → Fin (L + 1) =>
      (∑ i, (max (x i).val (y i).val - min (x i).val (y i).val)) ≤ 1) s t := by
  classical
  let Δ (x : Fin r → Fin (L + 1)) :=
    ∑ i, (max (x i).val (t i).val - min (x i).val (t i).val)
  suffices h : ∀ m : ℕ, ∀ x, Δ x = m → ReflTransGen (fun x y : Fin r → Fin (L + 1) =>
      (∑ i, (max (x i).val (y i).val - min (x i).val (y i).val)) ≤ 1) x t from h (Δ s) s rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x hm
    by_cases hxt : x = t
    · subst x
      exact .refl
    · obtain ⟨i, hi⟩ := not_forall.mp (fun h => hxt (funext h))
      have hvals : (x i).val ≠ (t i).val := fun h => hi (Fin.ext h)
      let a := (x i).val
      let b := (t i).val
      have ha : a < L + 1 := (x i).isLt
      have hb : b < L + 1 := (t i).isLt
      have hn : a ≠ b := hvals
      let c := if a < b then a + 1 else a - 1
      have hc : c < L + 1 := by dsimp [c]; split <;> omega
      let y := Function.update x i (⟨c, hc⟩ : Fin (L + 1))
      have hy : (y i).val = c := by simp [y]
      have hyo (j : Fin r) (hj : j ≠ i) : y j = x j := update_of_ne hj _ _
      have hstep : (∑ j, (max (x j).val (y j).val - min (x j).val (y j).val)) ≤ 1 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hy]
        have hzero : (∑ j ∈ Finset.univ.erase i,
            (max (x j).val (y j).val - min (x j).val (y j).val)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [hyo j (Finset.ne_of_mem_erase hj), max_self, min_self, Nat.sub_self]
        rw [hzero, zero_add]
        change max a c - min a c ≤ 1
        dsimp [c]
        split <;> omega
      have hdec : Δ y < Δ x := by
        dsimp [Δ]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
          ← Finset.sum_erase_add _ _ (Finset.mem_univ i), hy]
        have hsums : (∑ j ∈ Finset.univ.erase i,
            (max (y j).val (t j).val - min (y j).val (t j).val)) =
            ∑ j ∈ Finset.univ.erase i, (max (x j).val (t j).val - min (x j).val (t j).val) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hyo j (Finset.ne_of_mem_erase hj)]
        rw [hsums, Nat.add_lt_add_iff_left]
        change max c b - min c b < max a b - min a b
        dsimp [c]
        split <;> omega
      apply ReflTransGen.trans (b := y)
      · exact ReflTransGen.single hstep
      · exact ih (Δ y) (hm ▸ hdec) y rfl

theorem half_cap_graph_connected (hLn : L ≤ n) (a b : Cap (halfGraph r L) n) :
    ReflTransGen (fun x y : Cap (halfGraph r L) n => Near (r * L) x.1 y.1) a b := by
  let e := halfCapEquiv (r := r) hLn
  have walk := coordinate_grid_connected (e.symm a) (e.symm b)
  have mapped : ReflTransGen (fun x y : Cap (halfGraph r L) n => Near (r * L) x.1 y.1)
      (e (e.symm a)) (e (e.symm b)) :=
    walk.lift e (fun x y h => by
      have he := half_cap_common hLn x y
      unfold Near
      change r * L ≤ common (halfCapEquiv hLn x).1 (halfCapEquiv hLn y).1 + 1
      omega)
  simpa only [Equiv.apply_symm_apply] using mapped

end VicinalCapacity
