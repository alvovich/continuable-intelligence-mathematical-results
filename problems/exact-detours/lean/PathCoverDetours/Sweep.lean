import PathCoverDetours.Arms

/-! # An attaining route -/

open scoped BigOperators

namespace PathCoverDetours

variable {k r : ℕ}

/-- The center, one fixed short token, and the scheduled long-arm tokens. -/
def configuration (hk : 3 ≤ k) (a : Fin 4) (ha : a ≠ 3) (e : Fin r → ℕ) :
    Finset (Vertex (lengths k r)) :=
  insert root (insert (shortTip hk a ha) (longTokens hk e))

theorem configuration_cover (hk : 3 ≤ k) (hr : 0 < r)
    (a : Fin 4) (ha : a ≠ 3) {e : Fin r → ℕ} (he : ∀ i, e i ≤ shift k)
    (hm : Monotone e) :
    Cover k (configuration hk a ha e) :=
  cover_with_root hk hr he hm (by simp [configuration])
    (fun _ hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv))

/-- All indices greater than the active one have completed their inward shifts. -/
def schedule (k : ℕ) (i t : ℕ) (j : Fin r) : ℕ :=
  if i < j.val then shift k else if i = j.val then t else 0

theorem schedule_bound (i t : ℕ) (ht : t ≤ shift k) :
    ∀ j : Fin r, schedule k i t j ≤ shift k := by
  intro j
  unfold schedule
  split
  · exact le_rfl
  · split <;> omega

theorem schedule_mono (i t : ℕ) (ht : t ≤ shift k) :
    Monotone (schedule k (r := r) i t) := by
  intro j l hjl
  change j.val ≤ l.val at hjl
  unfold schedule
  split <;> split <;> (try split) <;> (try split) <;> omega

theorem schedule_succ (i : ℕ) (j : Fin r) :
    schedule k (i + 1) (shift k) j = schedule k i 0 j := by
  unfold schedule
  split <;> split <;> (try split) <;> (try split) <;> omega

theorem schedule_top (j : Fin r) : schedule k r (shift k) j = 0 := by
  have hj := j.isLt
  unfold schedule
  split <;> (try split) <;> omega

theorem schedule_bottom (j : Fin r) : schedule k 0 (shift k) j = shift k := by
  unfold schedule
  split <;> (try split) <;> omega

theorem schedule_at {i : ℕ} {j : Fin r} (h : j.val = i) (t : ℕ) :
    schedule k i t j = t := by simp [schedule, h]

theorem schedule_off {i : ℕ} {j : Fin r} (h : j.val ≠ i) (t u : ℕ) :
    schedule k i t j = schedule k i u j := by
  simp [schedule, Ne.symm h]

theorem longVertex_inj (hk : 3 ≤ k) {e : Fin r → ℕ}
    (he : ∀ i, e i ≤ shift k) (hm : Monotone e) :
    Function.Injective (fun i : Fin r =>
      tip (L := lengths k r) 3 (longDepth k e i) (longDepth_lt hk e i)) := by
  intro i j h
  exact (longDepth_mono hk he hm).injective (tip_injective h)

theorem schedule_slide (hk : 3 ≤ k) (hr : 0 < r) (a : Fin 4) (ha : a ≠ 3)
    (i : Fin r) {t : ℕ} (ht : t + 1 ≤ shift k) :
    Slide (L := lengths k r) k (configuration hk a ha (schedule k i.val t))
      (configuration hk a ha (schedule k i.val (t + 1))) := by
  let e := schedule k (r := r) i.val t
  let e' := schedule k (r := r) i.val (t + 1)
  let f := fun j : Fin r => tip (L := lengths k r) 3 (longDepth k e j) (longDepth_lt hk e j)
  let f' := fun j : Fin r => tip (L := lengths k r) 3 (longDepth k e' j) (longDepth_lt hk e' j)
  let S := configuration hk a ha e
  let T := configuration hk a ha e'
  have hb := schedule_bound (r := r) i.val t (by omega : t ≤ shift k)
  have hb' := schedule_bound (r := r) i.val (t + 1) ht
  have hm := schedule_mono (r := r) i.val t (by omega : t ≤ shift k)
  have hm' := schedule_mono (r := r) i.val (t + 1) ht
  have hfi := longVertex_inj hk hb hm
  have hfi' := longVertex_inj hk hb' hm'
  have hdep : longDepth k e' i + 1 = longDepth k e i := by
    unfold longDepth
    change base k i.val - schedule k i.val (t + 1) i + 1 =
      base k i.val - schedule k i.val t i
    rw [schedule_at rfl, schedule_at rfl]
    have hbase := shift_le_base hk i.val
    omega
  have hsame (j : Fin r) (hj : j ≠ i) : f' j = f j := by
    have hval : j.val ≠ i.val := fun heq => hj (Fin.ext heq)
    have hh := schedule_off (k := k) hval (t + 1) t
    have hdep' : longDepth k e' j = longDepth k e j := by
      unfold longDepth
      exact congrArg (base k j.val - ·) hh
    exact congrArg (fun z : Fin (lengths k r 3) => (some ⟨3, z⟩ : Vertex (lengths k r)))
      (Fin.ext (a := ⟨_, longDepth_lt hk e' j⟩) (b := ⟨_, longDepth_lt hk e j⟩) hdep')
  have hne : f' i ≠ f i := by
    intro heq
    have hd := tip_injective heq
    omega
  have hnotS : f' i ∉ S := by
    simp only [S, configuration, Finset.mem_insert]
    rintro (heq | heq | hlong)
    · cases heq
    · exact ha (tip_arm_eq heq).symm
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hlong
      change f j = f' i at hj
      by_cases hj' : j = i
      · subst j
        exact hne hj.symm
      · rw [← hsame j hj'] at hj
        exact hj' (hfi' hj)
  have hfS : f i ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, by simp, rfl⟩))
  have hset : T = insert (f' i) (S.erase (f i)) := by
    ext v
    simp only [T, S, configuration, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | rfl | hv)
      · exact Or.inr ⟨by simp [f], Or.inl rfl⟩
      · exact Or.inr ⟨fun heq => ha (tip_arm_eq heq), Or.inr (Or.inl rfl)⟩
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
        change f' j = v at hj
        subst v
        by_cases hji : j = i
        · subst j
          exact Or.inl rfl
        · rw [hsame j hji]
          exact Or.inr ⟨fun heq => hji (hfi heq), Or.inr (Or.inr
            (Finset.mem_image.mpr ⟨j, by simp, rfl⟩))⟩
    · rintro (rfl | ⟨hneq, rfl | rfl | hv⟩)
      · exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨i, by simp, rfl⟩))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
        change f j = v at hj
        subst v
        have hji : j ≠ i := fun heq => hneq (congrArg f heq)
        exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨j, by simp, hsame j hji⟩))
  exact ⟨configuration_cover hk hr a ha hb hm, configuration_cover hk hr a ha hb' hm',
    f i, hfS, f' i, hnotS, ⟨rfl, Or.inr hdep⟩, hset⟩

theorem move_one_token (hk : 3 ≤ k) (hr : 0 < r) (a : Fin 4) (ha : a ≠ 3)
    (i : Fin r) (t : ℕ) (ht : t ≤ shift k) :
    Route (L := lengths k r) k t (configuration hk a ha (schedule k i.val 0))
      (configuration hk a ha (schedule k i.val t)) := by
  induction t with
  | zero => exact Route.nil _
  | succ t ih =>
    have h := (ih (by omega)).append
      (Route.cons (schedule_slide hk hr a ha i ht) (Route.nil _))
    exact h

theorem preparation_suffix (hk : 3 ≤ k) (hr : 0 < r) (a : Fin 4) (ha : a ≠ 3)
    (m : ℕ) (hm : m ≤ r) :
    Route (L := lengths k r) k (m * shift k) (configuration hk a ha (fun _ => 0))
      (configuration hk a ha (schedule k (r - m) (shift k))) := by
  induction m with
  | zero =>
    simp only [Nat.zero_mul, Nat.sub_zero]
    have he : schedule k (r := r) r (shift k) = fun _ => 0 := funext schedule_top
    rw [he]
    exact Route.nil _
  | succ m ih =>
    let i : Fin r := ⟨r - (m + 1), by omega⟩
    have hi : r - m = i.val + 1 := by change r - m = r - (m + 1) + 1; omega
    have he : schedule k (r := r) (r - m) (shift k) = schedule k i.val 0 := by
      rw [hi]
      exact funext (schedule_succ i.val)
    have hstart := ih (by omega)
    rw [he] at hstart
    have hmove := move_one_token hk hr a ha i (shift k) le_rfl
    exact Nat.add_mul m 1 (shift k) ▸
      (by simpa only [Nat.one_mul] using hstart.append hmove)

theorem preparation (hk : 3 ≤ k) (hr : 0 < r) (a : Fin 4) (ha : a ≠ 3) :
    Route (L := lengths k r) k (r * shift k) (configuration hk a ha (fun _ => 0))
      (configuration hk a ha (fun _ => shift k)) := by
  have h := preparation_suffix hk hr a ha r le_rfl
  have he : schedule k (r := r) 0 (shift k) = fun _ => shift k :=
    funext schedule_bottom
  simpa only [Nat.sub_self, he] using h

theorem center_slide (hk : 3 ≤ k) (hr : 0 < r) {a b : Fin 4}
    (ha : a ≠ 3) (hb : b ≠ 3) (hab : a ≠ b) :
    Slide (L := lengths k r) k (configuration hk a ha (fun _ => shift k))
      (insert (shortTip hk a ha) (insert (shortTip hk b hb)
        (longTokens hk (fun _ => shift k)))) := by
  refine ⟨configuration_cover hk hr a ha (fun _ => le_rfl) (fun _ _ _ => le_rfl),
    middle_cover hk hr ha hb hab, root, by simp [configuration], shortTip hk b hb,
    ?_, rfl, ?_⟩
  · simp only [configuration, Finset.mem_insert]
    rintro (hh | hh | hh)
    · cases hh
    · exact hab (tip_arm_eq hh).symm
    · exact shortTip_not_long hk hb _ hh
  · have hnone : root ∉ insert (shortTip hk a ha) (longTokens hk (r := r) (fun _ => shift k)) :=
      by simp [shortTip]
    simp only [configuration, Finset.erase_insert hnone]
    exact Finset.insert_comm _ _ _

/-- The two named endpoints of the detour family. -/
def source (hk : 3 ≤ k) (r : ℕ) : Finset (Vertex (lengths k r)) :=
  configuration hk 0 (by decide) (fun _ => 0)

/-- The same tokens with the extra token in the second short arm. -/
def target (hk : 3 ≤ k) (r : ℕ) : Finset (Vertex (lengths k r)) :=
  configuration hk 1 (by decide) (fun _ => 0)

theorem attaining_route (hk : 3 ≤ k) (hr : 0 < r) :
    Route k (2 * r * shift k + 2) (source hk r) (target hk r) := by
  have pA := preparation hk hr 0 (by decide)
  have pB := preparation hk hr 1 (by decide)
  have sA := center_slide hk hr (a := 0) (b := 1) (by decide) (by decide) (by decide)
  have sB := center_slide hk hr (a := 1) (b := 0) (by decide) (by decide) (by decide)
  rw [Finset.insert_comm] at sB
  have h := pA.append (Route.cons sA (Route.cons sB.reverse pB.reverse))
  simpa [source, target, Nat.mul_assoc, Nat.two_mul, Nat.add_mul, Nat.add_assoc] using h

end PathCoverDetours
