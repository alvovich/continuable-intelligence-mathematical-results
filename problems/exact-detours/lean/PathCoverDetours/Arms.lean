import PathCoverDetours.Graph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma

/-! # Coordinates, covers and the preparation sweep -/

open scoped BigOperators

namespace PathCoverDetours

/-- The fourth arm is long, and the others have the same length. -/
def lengths (k r : ℕ) (a : Fin 4) : ℕ :=
  if a = 3 then k * r else k / 2

@[simp] theorem long_length (k r : ℕ) : lengths k r 3 = k * r := rfl

theorem short_length (k r : ℕ) {a : Fin 4} (ha : a ≠ 3) :
    lengths k r a = k / 2 := if_neg ha

/-- How far each long-arm token must travel before the first center slide. -/
def shift (k : ℕ) : ℕ := k - (k - 1) / 2

variable {k r : ℕ}

theorem shift_pos (hk : 3 ≤ k) : 0 < shift k := by
  unfold shift
  omega

theorem shift_lt (hk : 3 ≤ k) : shift k < k := by
  unfold shift
  omega

/-- The long-arm coordinate before any shift, in zero-based depth. -/
def base (k i : ℕ) : ℕ := (i + 1) * k - 1

theorem base_succ (hk : 3 ≤ k) (i : ℕ) :
    base k (i + 1) = base k i + k := by
  simp only [base, Nat.add_mul, Nat.one_mul]
  omega

theorem base_lt (hk : 3 ≤ k) {i : ℕ} (hi : i < r) : base k i < k * r := by
  have hle := Nat.mul_le_mul_right k (show i + 1 ≤ r by omega)
  rw [Nat.mul_comm r k] at hle
  have hp : 0 < (i + 1) * k := Nat.mul_pos (by omega) (by omega)
  unfold base
  omega

theorem shift_le_base (hk : 3 ≤ k) (i : ℕ) : shift k ≤ base k i := by
  have hs := shift_lt hk
  simp only [base, Nat.add_mul, Nat.one_mul]
  omega

/-- A bounded schedule of inward shifts for the long-arm tokens. -/
def longDepth (k : ℕ) (e : Fin r → ℕ) (i : Fin r) : ℕ := base k i.val - e i

theorem longDepth_lt (hk : 3 ≤ k) (e : Fin r → ℕ) (i : Fin r) :
    longDepth k e i < k * r :=
  (Nat.sub_le ..).trans_lt (base_lt hk i.isLt)

theorem longDepth_step (hk : 3 ≤ k) {e : Fin r → ℕ}
    (he : ∀ i, e i ≤ shift k) (hm : Monotone e) {i j : Fin r} (hij : j.val = i.val + 1) :
    longDepth k e i < longDepth k e j ∧ longDepth k e j ≤ longDepth k e i + k := by
  have hie := he i
  have hje := he j
  have hs := shift_lt hk
  have hmono := hm (show i ≤ j by change i.val ≤ j.val; omega)
  have hbase := base_succ hk i.val
  rw [← hij] at hbase
  have hlow := shift_le_base hk i.val
  have hlow' := shift_le_base hk j.val
  unfold longDepth
  omega

theorem longDepth_mono (hk : 3 ≤ k) {e : Fin r → ℕ}
    (he : ∀ i, e i ≤ shift k) (hm : Monotone e) :
    StrictMono (longDepth k e) := by
  cases r with
  | zero => intro i; exact i.elim0
  | succ r =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact (longDepth_step hk he hm (i := i.castSucc) (j := i.succ) rfl).1

/-- Long-arm tokens given by their occupied depths. -/
def longTokens (hk : 3 ≤ k) (e : Fin r → ℕ) : Finset (Vertex (lengths k r)) :=
  Finset.univ.image fun i => tip 3 (longDepth k e i) (longDepth_lt hk e i)

theorem mem_longTokens (hk : 3 ≤ k) {e : Fin r → ℕ} {a : Fin 4} {d : ℕ}
    {h : d < lengths k r a} :
    tip a d h ∈ longTokens hk e ↔ a = 3 ∧ ∃ i, longDepth k e i = d := by
  constructor
  · intro hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact ⟨(tip_arm_eq hi).symm, i, congrArg depth hi⟩
  · rintro ⟨ha, i, hi⟩
    subst a
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_univ _, ?_⟩
    exact congrArg (fun t : Fin (lengths k r 3) => (some ⟨3, t⟩ : Vertex (lengths k r)))
      (Fin.ext (a := ⟨_, longDepth_lt hk e i⟩) (b := ⟨_, h⟩) hi)

@[simp] theorem root_not_mem_longTokens (hk : 3 ≤ k) (e : Fin r → ℕ) :
    root ∉ longTokens hk e := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
  cases hi

theorem short_positive (hk : 3 ≤ k) {a : Fin 4} (ha : a ≠ 3) :
    0 < lengths k r a := by rw [short_length k r ha]; omega

/-- The first vertex of a short arm. -/
def shortTip (hk : 3 ≤ k) (a : Fin 4) (ha : a ≠ 3) : Vertex (lengths k r) :=
  tip a 0 (short_positive hk ha)

theorem shortTip_not_long (hk : 3 ≤ k) {a : Fin 4} (ha : a ≠ 3) (e : Fin r → ℕ) :
    shortTip hk a ha ∉ longTokens hk e := fun hm => ha ((mem_longTokens hk).mp hm).1

theorem hit_long_interval (hk : 3 ≤ k) (hr : 0 < r) {e : Fin r → ℕ}
    (he : ∀ i, e i ≤ shift k) (hm : Monotone e) {s : ℕ} (hs : s + k ≤ k * r) :
    ∃ i, s ≤ longDepth k e i ∧ longDepth k e i < s + k := by
  let j : Fin r := ⟨r - 1, by omega⟩
  have hj : s ≤ longDepth k e j := by
    have hjv : j.val + 1 = r := by dsimp [j]; omega
    have hh := he j
    have hshift := shift_lt hk
    unfold longDepth base
    rw [hjv, Nat.mul_comm r k]
    omega
  let P := fun i : ℕ => ∃ hi : i < r, s ≤ longDepth k e ⟨i, hi⟩
  have hP : ∃ i, P i := ⟨j.val, j.isLt, hj⟩
  obtain ⟨hi, his⟩ := Nat.find_spec hP
  let i : Fin r := ⟨Nat.find hP, hi⟩
  refine ⟨i, his, ?_⟩
  by_cases hz : i.val = 0
  · unfold longDepth base
    rw [hz, Nat.zero_add, Nat.one_mul]
    omega
  · let prev : Fin r := ⟨i.val - 1, by omega⟩
    have hp : ¬ P prev.val := Nat.find_min hP (by change i.val - 1 < i.val; omega)
    have hprev : longDepth k e prev < s := by
      by_contra! hl
      exact hp ⟨prev.isLt, hl⟩
    have hstep := (longDepth_step hk he hm (i := prev) (j := i)
      (by change i.val = i.val - 1 + 1; omega)).2
    omega

theorem cover_with_root (hk : 3 ≤ k) (hr : 0 < r) {e : Fin r → ℕ}
    (he : ∀ i, e i ≤ shift k) (hm : Monotone e) {S : Finset (Vertex (lengths k r))}
    (hroot : root ∈ S) (hsub : longTokens hk e ⊆ S) : Cover k S := by
  apply (cover_iff_intervals_prefixes (by omega) S).mpr
  refine ⟨?_, fun h => (h hroot).elim⟩
  intro a s hs
  by_cases ha : a = 3
  · subst a
    obtain ⟨i, his, hik⟩ := hit_long_interval hk hr he hm hs
    exact ⟨_, longDepth_lt hk e i, his, hik, hsub (Finset.mem_image.mpr ⟨i, by simp, rfl⟩)⟩
  · rw [short_length k r ha] at hs
    omega

theorem middle_cover (hk : 3 ≤ k) (hr : 0 < r) {a b : Fin 4}
    (ha : a ≠ 3) (hb : b ≠ 3) (hab : a ≠ b) :
    Cover (L := lengths k r) k (insert (shortTip hk a ha) (insert (shortTip hk b hb)
      (longTokens hk (fun _ => shift k)))) := by
  let S : Finset (Vertex (lengths k r)) := insert (shortTip hk a ha) (insert (shortTip hk b hb)
    (longTokens hk (fun _ => shift k)))
  have hshort {c : Fin 4} {m : ℕ} (hm : 0 < m) (hc : c = a ∨ c = b) :
      ∃ d, ∃ hd : d < lengths k r c, d < m ∧ tip c d hd ∈ S := by
    rcases hc with rfl | rfl
    · exact ⟨0, short_positive hk ha, hm, by simp [S, shortTip]⟩
    · exact ⟨0, short_positive hk hb, hm, by simp [S, shortTip]⟩
  have hlong {m : ℕ} (hm : (k - 1) / 2 ≤ m) :
      ∃ d, ∃ hd : d < lengths k r 3, d < m ∧ tip 3 d hd ∈ S := by
    let i : Fin r := ⟨0, hr⟩
    refine ⟨_, longDepth_lt hk (fun _ => shift k) i, ?_, ?_⟩
    · change base k 0 - shift k < m
      unfold base shift
      omega
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨i, by simp, rfl⟩
  apply (cover_iff_intervals_prefixes (by omega) S).mpr
  constructor
  · intro c s hs
    by_cases hc : c = 3
    · subst c
      obtain ⟨i, his, hik⟩ := hit_long_interval hk hr (fun _ => le_rfl)
        (fun _ _ _ => le_rfl) hs
      exact ⟨_, longDepth_lt hk _ i, his, hik, Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, by simp, rfl⟩))⟩
    · rw [short_length k r hc] at hs
      omega
  · intro _ c d hcd m n hmc hnd hlen
    by_cases hca : c = a ∨ c = b
    · by_cases hm : 0 < m
      · exact Or.inl (hshort hm hca)
      · have hm0 : m = 0 := by omega
        by_cases hd : d = 3
        · subst d
          exact Or.inr (hlong (by omega))
        · rw [short_length k r hd] at hnd
          omega
    · by_cases hda : d = a ∨ d = b
      · by_cases hn : 0 < n
        · exact Or.inr (hshort hn hda)
        · have hn0 : n = 0 := by omega
          by_cases hc : c = 3
          · subst c
            exact Or.inl (hlong (by omega))
          · rw [short_length k r hc] at hmc
            omega
      · by_cases hc : c = 3
        · subst c
          rw [short_length k r (Ne.symm hcd)] at hnd
          exact Or.inl (hlong (by omega))
        · by_cases hd : d = 3
          · subst d
            rw [short_length k r hc] at hmc
            exact Or.inr (hlong (by omega))
          · exfalso
            have hcA : c ≠ a := fun h => hca (Or.inl h)
            have hcB : c ≠ b := fun h => hca (Or.inr h)
            have hdA : d ≠ a := fun h => hda (Or.inl h)
            have hdB : d ≠ b := fun h => hda (Or.inr h)
            have ha' : a.val ≠ 3 := fun h => ha (Fin.ext h)
            have hb' : b.val ≠ 3 := fun h => hb (Fin.ext h)
            have hc' : c.val ≠ 3 := fun h => hc (Fin.ext h)
            have hd' : d.val ≠ 3 := fun h => hd (Fin.ext h)
            have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
            have hac' : a.val ≠ c.val := fun h => hcA (Fin.ext h.symm)
            have had' : a.val ≠ d.val := fun h => hdA (Fin.ext h.symm)
            have hbc' : b.val ≠ c.val := fun h => hcB (Fin.ext h.symm)
            have hbd' : b.val ≠ d.val := fun h => hdB (Fin.ext h.symm)
            have hcd' : c.val ≠ d.val := fun h => hcd (Fin.ext h)
            omega

end PathCoverDetours
