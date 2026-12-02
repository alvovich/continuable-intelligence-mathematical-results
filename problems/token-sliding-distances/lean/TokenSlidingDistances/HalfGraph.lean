import TokenSlidingDistances.Model
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

namespace TokenSlidingDistances

/-- Vertices are indexed in increasing order on the left and decreasing order on the right. -/
abbrev Vertex (n : ℕ) := Fin n ⊕ Fin n

/-- In the transformed indices the cross edge condition is `right ≤ left`. -/
def halfGraph (n : ℕ) : SimpleGraph (Vertex n) where
  Adj
    | .inl p, .inr q => q ≤ p
    | .inr q, .inl p => q ≤ p
    | _, _ => False
  symm := ⟨by
    rintro (p | p) (q | q) h <;> exact h⟩
  loopless := ⟨by
    rintro (p | p) h <;> exact h⟩

/-- A signed-threshold realization of the transformed half-graph. -/
def signedLabel {n : ℕ} : Vertex n → ℝ
  | .inl p => (p.val : ℝ) + 1
  | .inr q => (q.val : ℝ) - (n : ℝ)

theorem signedLabel_bound {n : ℕ} (v : Vertex n) :
    |signedLabel v| < min (2 * (n : ℝ) + 1) ((n : ℝ) + 1) := by
  rcases v with p | q
  · have hp : (p.val : ℝ) < n := by exact_mod_cast p.isLt
    dsimp [signedLabel]
    rw [lt_min_iff, abs_lt, abs_lt]
    constructor <;> constructor <;> linarith
  · have hq : (q.val : ℝ) < n := by exact_mod_cast q.isLt
    dsimp [signedLabel]
    rw [lt_min_iff, abs_lt, abs_lt]
    constructor <;> constructor <;> linarith

theorem halfGraph_signed_threshold {n : ℕ} (x y : Vertex n) :
    (halfGraph n).Adj x y ↔ 2 * (n : ℝ) + 1 ≤ |signedLabel x + signedLabel y| ∨
      (n : ℝ) + 1 ≤ |signedLabel x - signedLabel y| := by
  have hsum : ¬ 2 * (n : ℝ) + 1 ≤ |signedLabel x + signedLabel y| := by
    have hxb : |signedLabel x| ≤ n := by
      rcases x with p | q
      · have hp : (p.val : ℝ) + 1 ≤ n := by exact_mod_cast p.isLt
        rw [signedLabel, abs_le]
        constructor <;> linarith
      · have hq : (q.val : ℝ) < n := by exact_mod_cast q.isLt
        rw [signedLabel, abs_le]
        constructor <;> linarith
    have hyb : |signedLabel y| ≤ n := by
      rcases y with p | q
      · have hp : (p.val : ℝ) + 1 ≤ n := by exact_mod_cast p.isLt
        rw [signedLabel, abs_le]
        constructor <;> linarith
      · have hq : (q.val : ℝ) < n := by exact_mod_cast q.isLt
        rw [signedLabel, abs_le]
        constructor <;> linarith
    have htri := abs_add_le (signedLabel x) (signedLabel y)
    linarith
  rw [or_iff_right hsum]
  rcases x with p | p <;> rcases y with q | q
  · have hp : (p.val : ℝ) < n := by exact_mod_cast p.isLt
    have hq : (q.val : ℝ) < n := by exact_mod_cast q.isLt
    change False ↔ (n : ℝ) + 1 ≤ |(p.val : ℝ) + 1 - ((q.val : ℝ) + 1)|
    rw [false_iff, not_le, abs_lt]
    constructor <;> linarith
  · change q ≤ p ↔ (n : ℝ) + 1 ≤ |(p.val : ℝ) + 1 - ((q.val : ℝ) - n)|
    have hq : (q.val : ℝ) < n := by exact_mod_cast q.isLt
    rw [abs_of_nonneg (by linarith)]
    change q.val ≤ p.val ↔ _
    rw [← Nat.cast_le (α := ℝ)]
    constructor <;> intro h <;> linarith
  · change p ≤ q ↔ (n : ℝ) + 1 ≤ |(p.val : ℝ) - n - ((q.val : ℝ) + 1)|
    have hp : (p.val : ℝ) < n := by exact_mod_cast p.isLt
    rw [abs_of_nonpos (by linarith)]
    change p.val ≤ q.val ↔ _
    rw [← Nat.cast_le (α := ℝ)]
    constructor <;> intro h <;> linarith
  · have hp : (p.val : ℝ) < n := by exact_mod_cast p.isLt
    have hq : (q.val : ℝ) < n := by exact_mod_cast q.isLt
    change False ↔ (n : ℝ) + 1 ≤ |(p.val : ℝ) - n - ((q.val : ℝ) - n)|
    rw [false_iff, not_le, abs_lt]
    constructor <;> linarith

theorem halfGraph_twin_free {n : ℕ} {x y : Vertex n}
    (h : ∀ v, (halfGraph n).Adj x v ↔ (halfGraph n).Adj y v) : x = y := by
  rcases x with p | p <;> rcases y with q | q
  · apply congrArg Sum.inl
    exact le_antisymm ((h (.inr p)).mp le_rfl) ((h (.inr q)).mpr le_rfl)
  · exact False.elim ((h (.inr p)).mp le_rfl)
  · exact False.elim ((h (.inl p)).mp le_rfl)
  · apply congrArg Sum.inr
    exact le_antisymm ((h (.inl q)).mpr le_rfl) ((h (.inl p)).mp le_rfl)

def isLeft {n : ℕ} (v : Vertex n) : Bool :=
  match v with
  | .inl _ => true
  | .inr _ => false

def leftCount {n : ℕ} (I : Finset (Vertex n)) : ℕ :=
  (I.filter (fun x => isLeft x = true)).card

theorem leftCount_insert {n : ℕ} {F : Finset (Vertex n)} {x : Vertex n} (hx : x ∉ F) :
    leftCount (insert x F) = leftCount F + (if isLeft x = true then 1 else 0) := by
  unfold leftCount
  rw [Finset.filter_insert]
  split
  · exact Finset.card_insert_of_notMem (fun h => hx (Finset.mem_filter.mp h).1)
  · exact (Nat.add_zero _).symm

theorem leftCount_step {n w : ℕ} {I J : Finset (Vertex n)}
    (s : Slide (halfGraph n) w I J) :
    leftCount J ≤ leftCount I + w ∧ leftCount I ≤ leftCount J + w := by
  obtain ⟨F, x, y, _, ⟨rfl, hx, hy, hxy⟩, rfl, rfl⟩ := s
  rw [leftCount_insert hx.1, leftCount_insert hy.1]
  rcases x with p | p <;> rcases y with q | q
  · exact False.elim hxy
  · simp [isLeft]; omega
  · simp [isLeft]; omega
  · exact False.elim hxy

theorem leftCount_walk {n w : ℕ} {I J : Finset (Vertex n)}
    (s : Walk (Slide (halfGraph n)) w I J) :
    leftCount J ≤ leftCount I + w ∧ leftCount I ≤ leftCount J + w := by
  induction s with
  | nil => simp
  | cons step _ ih =>
    have h := leftCount_step step
    omega

private def delta (b : Bool) : ℕ := if b then 1 else 0

private theorem delta_le (b : Bool) : delta b ≤ 1 := by
  cases b <;> decide

private theorem delta_injective : Function.Injective delta := by
  intro b c h
  cases b <;> cases c <;> simp_all [delta]

private def leftSlot {k : ℕ} (i : Fin k) (b : Bool) : Fin (2 * k) :=
  ⟨2 * i.val + delta b, by have := i.isLt; have := delta_le b; omega⟩

private def rightSlot {k : ℕ} (i : Fin k) : Fin (2 * k) :=
  ⟨2 * i.val, by have := i.isLt; omega⟩

private def slot {k : ℕ} (m : ℕ) (bits : Fin k → Bool) (i : Fin k) : Vertex (2 * k) :=
  if i.val < m then .inl (leftSlot i (bits i)) else .inr (rightSlot i)

private theorem leftSlot_eq {k : ℕ} {i j : Fin k} {b c : Bool}
    (h : leftSlot i b = leftSlot j c) : i = j ∧ b = c := by
  have e := congrArg Fin.val h
  change 2 * i.val + delta b = 2 * j.val + delta c at e
  have hb := delta_le b
  have hc := delta_le c
  have hij : i.val = j.val := by omega
  exact ⟨Fin.ext hij, delta_injective (by omega)⟩

private theorem rightSlot_eq {k : ℕ} {i j : Fin k} (h : rightSlot i = rightSlot j) :
    i = j := by
  have e := congrArg Fin.val h
  change 2 * i.val = 2 * j.val at e
  exact Fin.ext (by omega)

private theorem slot_injective {k m : ℕ} (bits : Fin k → Bool) :
    Function.Injective (slot m bits) := by
  intro i j h
  unfold slot at h
  split at h <;> split at h
  · exact (leftSlot_eq (Sum.inl.inj h)).1
  · cases h
  · cases h
  · exact rightSlot_eq (Sum.inr.inj h)

/-- At split `m` the first `m` slots are on the left, each with a binary choice. -/
def configuration {k : ℕ} (m : ℕ) (bits : Fin k → Bool) : Finset (Vertex (2 * k)) :=
  Finset.univ.image (slot m bits)

theorem configuration_card {k m : ℕ} (bits : Fin k → Bool) :
    (configuration m bits).card = k := by
  rw [configuration, Finset.card_image_of_injective _ (slot_injective bits)]
  simp

private theorem slot_nonadjacent {k m : ℕ} (bits : Fin k → Bool) (i j : Fin k) :
    ¬ (halfGraph (2 * k)).Adj (slot m bits i) (slot m bits j) := by
  unfold slot
  split <;> split
  · exact id
  · rename_i hi hj
    change ¬ (2 * j.val ≤ 2 * i.val + delta (bits i))
    have := delta_le (bits i)
    omega
  · rename_i hi hj
    change ¬ (2 * i.val ≤ 2 * j.val + delta (bits j))
    have := delta_le (bits j)
    omega
  · exact id

theorem configuration_independent {k m : ℕ} (bits : Fin k → Bool) :
    Independent (halfGraph (2 * k)) (configuration m bits) := by
  intro x hx y hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  exact slot_nonadjacent bits i j

theorem configuration_zero {k : ℕ} (bits : Fin k → Bool) :
    configuration 0 bits = configuration 0 (fun _ => false) := by
  unfold configuration
  apply Finset.image_congr
  intro i _
  simp [slot]

/-- Each split increase is a genuine legal slide of the next token. -/
theorem configuration_slide {k m : ℕ} (hm : m < k) (bits : Fin k → Bool) :
    Slide (halfGraph (2 * k)) 1 (configuration m bits) (configuration (m + 1) bits) := by
  let i : Fin k := ⟨m, hm⟩
  let F := (Finset.univ.erase i).image (slot m bits)
  have hsame : (Finset.univ.erase i).image (slot (m + 1) bits) = F := by
    apply Finset.image_congr
    intro j hj
    have hne := (Finset.mem_erase.mp hj).1
    have hv : j.val ≠ m := fun he => hne (Fin.ext he)
    unfold slot
    have he : j.val < m + 1 ↔ j.val < m := by omega
    simp only [he]
  have expand (t : ℕ) :
      configuration t bits =
        insert (slot t bits i) ((Finset.univ.erase i).image (slot t bits)) := by
    rw [← Finset.image_insert, Finset.insert_erase (Finset.mem_univ i)]
    rfl
  have hstart := expand m
  have hend := (expand (m + 1)).trans (congrArg (insert (slot (m + 1) bits i)) hsame)
  have fresh (t : ℕ) :
      slot t bits i ∉ (Finset.univ.erase i).image (slot t bits) := by
    intro h
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
    exact (Finset.mem_erase.mp hj).1 (slot_injective bits hji)
  have hs := (legal_insert_iff _ (fresh m)).mp (hstart ▸ configuration_independent bits)
  have he := (legal_insert_iff _ (hsame ▸ fresh (m + 1))).mp
    (hend ▸ configuration_independent bits)
  refine ⟨F, slot m bits i, slot (m + 1) bits i, hs.1, ⟨rfl, hs.2, he.2, ?_⟩, hstart, hend⟩
  have hi : i.val = m := rfl
  rw [slot, slot, if_neg (by omega : ¬ i.val < m), if_pos (by omega : i.val < m + 1)]
  change 2 * i.val ≤ 2 * i.val + delta (bits i)
  omega

/-- The common initial state has all its tokens on the right. -/
def start (k : ℕ) : Finset (Vertex (2 * k)) :=
  configuration 0 (fun _ => false)

theorem leftCount_start (k : ℕ) : leftCount (start k) = 0 := by
  unfold start leftCount configuration
  rw [Finset.filter_image]
  simp [slot, isLeft]

theorem configuration_path {k m : ℕ} (hm : m ≤ k) (bits : Fin k → Bool) :
    Walk (Slide (halfGraph (2 * k))) m (start k) (configuration m bits) := by
  induction m with
  | zero =>
    rw [configuration_zero]
    exact Walk.nil _
  | succ m ih =>
    have hstep := Walk.cons (configuration_slide (Nat.lt_of_succ_le hm) bits)
      (Walk.nil (configuration (m + 1) bits))
    simpa using (ih (Nat.le_of_succ_le hm)).append hstep

theorem leftCount_configuration {k m : ℕ} (hm : m ≤ k) (bits : Fin k → Bool) :
    leftCount (configuration m bits) = m := by
  unfold leftCount configuration
  rw [Finset.filter_image, Finset.card_image_of_injective _ (slot_injective bits)]
  have hfilter :
      (Finset.univ.filter (fun i : Fin k => isLeft (slot m bits i) = true)) =
        Finset.univ.map
          ⟨fun i : Fin m => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩,
            fun _ _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    have hleft : isLeft (slot m bits i) = true ↔ i.val < m := by
      by_cases hi : i.val < m <;> simp [slot, isLeft, hi]
    rw [hleft]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, hj⟩
      have he : j.val = i.val := congrArg Fin.val hj
      exact he ▸ j.isLt
  rw [hfilter, Finset.card_map]
  simp

theorem configuration_distance {k m : ℕ} (hm : m ≤ k) (bits : Fin k → Bool) :
    ExactDistance (Slide (halfGraph (2 * k))) (start k) (configuration m bits) m := by
  refine ⟨configuration_path hm bits, fun l p => ?_⟩
  have h := (leftCount_walk p).1
  simpa only [leftCount_configuration hm bits, leftCount_start, Nat.zero_add] using h

private def extendBits {k m : ℕ} (bits : Fin m → Bool) (i : Fin k) : Bool :=
  if h : i.val < m then bits ⟨i.val, h⟩ else false

/-- A distance layer carries an injective copy of every binary word of its length. -/
def layer {k m : ℕ} (hm : m ≤ k) : (Fin m → Bool) ↪ Finset (Vertex (2 * k)) where
  toFun bits := configuration m (extendBits bits)
  inj' := by
    intro f g h
    change configuration m (extendBits f) = configuration m (extendBits g) at h
    funext j
    let i : Fin k := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
    have hi : i.val < m := j.isLt
    have hx : Sum.inl (leftSlot i (f j)) ∈ configuration m (extendBits f) := by
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_univ _, ?_⟩
      simp [slot, hi, extendBits, i]
    rw [h] at hx
    obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp hx
    by_cases hlt : i'.val < m
    · rw [slot, if_pos hlt] at hi'
      obtain ⟨he, hb⟩ := leftSlot_eq (Sum.inl.inj hi')
      subst i'
      simpa [extendBits, hi, i, j.isLt] using hb.symm
    · simp [slot, hlt] at hi'

/-- Distinct word lengths yield disjoint distance layers. -/
def closerEmbedding (k : ℕ) :
    (Σ m : Fin k, Fin m.val → Bool) ↪ Finset (Vertex (2 * k)) where
  toFun p := layer (Nat.le_of_lt p.1.isLt) p.2
  inj' := by
    intro ⟨i, f⟩ ⟨j, g⟩ h
    change configuration i.val (extendBits f) = configuration j.val (extendBits g) at h
    have he := congrArg leftCount h
    rw [leftCount_configuration (Nat.le_of_lt i.isLt),
      leftCount_configuration (Nat.le_of_lt j.isLt)] at he
    have hij : i = j := Fin.ext he
    subst j
    have hfg := (layer (Nat.le_of_lt i.isLt)).injective h
    subst g
    rfl

theorem closer_distance {k : ℕ} (p : Σ m : Fin k, Fin m.val → Bool) :
    ExactDistance (Slide (halfGraph (2 * k))) (start k) (closerEmbedding k p) p.1.val :=
  configuration_distance (Nat.le_of_lt p.1.isLt) (extendBits p.2)

theorem target_distance (k : ℕ) :
    ExactDistance (Slide (halfGraph (2 * k))) (start k) (configuration k (fun _ => false)) k :=
  configuration_distance le_rfl _

theorem closer_index_card (k : ℕ) :
    Fintype.card (Σ m : Fin k, Fin m.val → Bool) = 2 ^ k - 1 := by
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin k, 2 ^ i.val) + 2 ^ k = 2 ^ (k + 1) - 1
    rw [ih, pow_succ]
    have hp : 0 < 2 ^ k := by positivity
    omega

/-- The range of the embedding consists of exactly this many strictly closer full states. -/
theorem exponential_closer_states (k : ℕ) :
    ∃ C : Finset (Finset (Vertex (2 * k))), C.card = 2 ^ k - 1 ∧
      ∀ I ∈ C, ∃ m < k, ExactDistance (Slide (halfGraph (2 * k))) (start k) I m := by
  refine ⟨Finset.univ.map (closerEmbedding k), ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_univ, closer_index_card]
  · intro I hI
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hI
    exact ⟨p.1.val, p.1.isLt, closer_distance p⟩

private theorem zero_left_departure {n w : ℕ} {I J : Finset (Vertex n)}
    {o : Fin n} (ho : o.val = 0) (s : Slide (halfGraph n) w I J)
    (hI : Sum.inl o ∈ I) (hJ : Sum.inl o ∉ J) : leftCount J = 0 := by
  obtain ⟨F, x, y, _, ⟨_, _, hy, hxy⟩, rfl, rfl⟩ := s
  have hn : Sum.inl o ∉ F := fun h => hJ (Finset.mem_insert_of_mem h)
  have he : Sum.inl o = x := (Finset.mem_insert.mp hI).resolve_right hn
  subst x
  rcases y with q | q
  · exact False.elim hxy
  · rw [leftCount_insert hy.1]
    change leftCount F + 0 = 0
    unfold leftCount
    rw [Nat.add_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv
    rcases v with p | p
    · have hq : q.val ≤ o.val := hxy
      exact False.elim ((hy.2 hv) (show q.val ≤ p.val by omega))
    · simp [isLeft]

private theorem walk_avoids_zero_left {n w : ℕ} {I J : Finset (Vertex n)}
    {o : Fin n} (ho : o.val = 0) (p : Walk (Slide (halfGraph n)) w I J)
    (hI : Sum.inl o ∈ I) (hJ : Sum.inl o ∉ J) :
    leftCount I + leftCount J ≤ w := by
  induction p with
  | nil => exact (hJ hI).elim
  | @cons a b X Y Z s p ih =>
    by_cases hY : Sum.inl o ∈ Y
    · have h₁ := (leftCount_step s).2
      have h₂ := ih hY hJ
      omega
    · have h₁ := (leftCount_step s).2
      have h₂ := (leftCount_walk p).1
      have hzero := zero_left_departure ho s hI hY
      omega

/-- Two all-left states differing only at their first token are distance `2 * k`. -/
theorem bottom_change_distance {k : ℕ} (hk : 0 < k) :
    ExactDistance (Slide (halfGraph (2 * k)))
      (configuration k (fun _ => false)) (configuration k (fun i => i.val == 0)) (2 * k) := by
  let b : Fin k → Bool := fun i => i.val == 0
  change ExactDistance _ (configuration k (fun _ => false)) (configuration k b) (2 * k)
  have hp := configuration_path (le_refl k) (fun _ => false)
  have hq := configuration_path (le_refl k) b
  have hroute := (hp.reverse (Slide.reverse _)).append hq
  refine ⟨by simpa [Nat.two_mul] using hroute, fun w p => ?_⟩
  let i : Fin k := ⟨0, hk⟩
  let o := leftSlot i false
  have ho : o.val = 0 := rfl
  have hI : Sum.inl o ∈ configuration k (fun _ => false) :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [slot, i, hk, o]⟩
  have hJ : Sum.inl o ∉ configuration k b := by
    intro hm
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    rw [slot, if_pos j.isLt] at hj
    obtain ⟨he, hb⟩ := leftSlot_eq (Sum.inl.inj hj)
    subst j
    simp [b, i] at hb
  have hbound := walk_avoids_zero_left ho p hI hJ
  simpa only [leftCount_configuration le_rfl, Nat.two_mul] using hbound

private def largeLeft {n : ℕ} (v : Vertex n) : Bool :=
  match v with
  | .inl p => decide (2 ≤ p.val)
  | .inr _ => false

theorem bottom_change_agrees_above_first_two (k : ℕ) :
    (configuration k (fun _ : Fin k => false)).filter (fun v => largeLeft v = true) =
      (configuration k (fun i => i.val == 0)).filter (fun v => largeLeft v = true) := by
  simp only [configuration, Finset.filter_image]
  ext v
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  have h (i : Fin k) :
      (largeLeft (slot k (fun _ => false) i) = true ∧ slot k (fun _ => false) i = v) ↔
        (largeLeft (slot k (fun j => j.val == 0) i) = true ∧
          slot k (fun j => j.val == 0) i = v) := by
    by_cases hi : i.val = 0
    · have hk : 0 < k := hi ▸ i.isLt
      simp [slot, largeLeft, leftSlot, delta, hi, hk]
    · have hb : (i.val == 0) = false := beq_eq_false_iff_ne.mpr hi
      simp only [slot, i.isLt, hb]
  exact exists_congr h

end TokenSlidingDistances
