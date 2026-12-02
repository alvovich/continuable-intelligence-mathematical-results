import Mathlib.Analysis.Subadditive
import Mathlib.Algebra.Order.Group.Pointwise.Interval

namespace DominatedMatrixGames

noncomputable section

open Set Filter Topology

variable {A B : Type*} [Nonempty A] [Nonempty B]

abbrev MinPolicy (A B : Type*) := List (A × B) → A
abbrev MaxPolicy (A B : Type*) := List (A × B) → A → B

/-- A policy prescribes every move of the designated player along a word. -/
def FollowsMin (σ : MinPolicy A B) (h w : List (A × B)) : Prop :=
  ∀ (i : ℕ) (r : A × B), w[i]? = some r → r.1 = σ (h ++ w.take i)

def FollowsMax (τ : MaxPolicy A B) (h w : List (A × B)) : Prop :=
  ∀ (i : ℕ) (r : A × B), w[i]? = some r → r.2 = τ (h ++ w.take i) r.1

/-- Each stage takes the supremum after the minimizer's move. -/
def value (A B : Type*) [Nonempty A] [Nonempty B] :
    ℕ → (List (A × B) → ℝ) → ℝ :=
  Nat.rec (fun f => f []) (fun _ prev f =>
    ⨅ a : A, ⨆ b : B, prev (fun w => f ((a, b) :: w)))

def BoundedAt (n : ℕ) (f : List (A × B) → ℝ) (lo hi : ℝ) : Prop :=
  ∀ w, w.length = n → lo ≤ f w ∧ f w ≤ hi

omit [Nonempty A] [Nonempty B] in
private theorem BoundedAt.tail {n : ℕ} {f : List (A × B) → ℝ} {lo hi : ℝ}
    (hf : BoundedAt (n + 1) f lo hi) (a : A) (b : B) :
    BoundedAt n (fun w => f ((a, b) :: w)) lo hi :=
  fun w hw => hf ((a, b) :: w) (by simp [hw])

theorem value_bounds {n : ℕ} {f : List (A × B) → ℝ} {lo hi : ℝ}
    (hf : BoundedAt n f lo hi) : lo ≤ value A B n f ∧ value A B n f ≤ hi := by
  induction n generalizing f with
  | zero => exact hf [] rfl
  | succ n ih =>
    have h (a : A) (b : B) := ih (hf.tail a b)
    have hu (a : A) : BddAbove (range fun b : B => value A B n (fun w => f ((a, b) :: w))) :=
      ⟨hi, by rintro _ ⟨b, rfl⟩; exact (h a b).2⟩
    have hv (a : A) :
        lo ≤ (⨆ b : B, value A B n (fun w => f ((a, b) :: w))) ∧
          (⨆ b : B, value A B n (fun w => f ((a, b) :: w))) ≤ hi := by
      exact ⟨le_ciSup_of_le (hu a) (Classical.choice ‹Nonempty B›) ((h a _).1),
        ciSup_le (fun b => (h a b).2)⟩
    have hl : BddBelow (range fun a : A => ⨆ b : B,
        value A B n (fun w => f ((a, b) :: w))) :=
      ⟨lo, by rintro _ ⟨a, rfl⟩; exact (hv a).1⟩
    exact ⟨le_ciInf (fun a => (hv a).1),
      ciInf_le_of_le hl (Classical.choice ‹Nonempty A›) ((hv _).2)⟩

theorem value_mono {n : ℕ} {f g : List (A × B) → ℝ} {l₁ u₁ l₂ u₂ : ℝ}
    (hf : BoundedAt n f l₁ u₁) (hg : BoundedAt n g l₂ u₂)
    (hle : ∀ w, w.length = n → f w ≤ g w) :
    value A B n f ≤ value A B n g := by
  induction n generalizing f g with
  | zero => exact hle [] rfl
  | succ n ih =>
    change (⨅ a : A, ⨆ b : B, value A B n (fun w => f ((a, b) :: w))) ≤
      (⨅ a : A, ⨆ b : B, value A B n (fun w => g ((a, b) :: w)))
    have hleft : BddBelow (range fun a : A => ⨆ b : B,
        value A B n (fun w => f ((a, b) :: w))) :=
      ⟨l₁, by rintro _ ⟨a, rfl⟩
              exact le_ciSup_of_le
                ⟨u₁, by rintro _ ⟨b, rfl⟩; exact (value_bounds (hf.tail a b)).2⟩
                (Classical.choice ‹Nonempty B›) (value_bounds (hf.tail a _)).1⟩
    have hright (a : A) : BddAbove (range fun b : B =>
        value A B n (fun w => g ((a, b) :: w))) :=
      ⟨u₂, by rintro _ ⟨b, rfl⟩; exact (value_bounds (hg.tail a b)).2⟩
    exact le_ciInf fun a => (ciInf_le hleft a).trans <| ciSup_le fun b =>
      (ih (hf.tail a b) (hg.tail a b) (fun w hw => hle _ (by simp [hw]))).trans
        (le_ciSup (hright a) b)

omit [Nonempty A] [Nonempty B] in
private theorem followMin_cons {σ : MinPolicy A B} {h w : List (A × B)} {r : A × B}
    (hw : FollowsMin σ h (r :: w)) :
    r.1 = σ h ∧ FollowsMin σ (h ++ [r]) w := by
  refine ⟨by simpa using hw 0 r rfl, ?_⟩
  intro i s hs
  simpa only [List.take_succ_cons, List.append_assoc, List.singleton_append] using
    hw (i + 1) s hs

omit [Nonempty A] [Nonempty B] in
private theorem followMax_cons {τ : MaxPolicy A B} {h w : List (A × B)} {r : A × B}
    (hw : FollowsMax τ h (r :: w)) :
    r.2 = τ h r.1 ∧ FollowsMax τ (h ++ [r]) w := by
  refine ⟨by simpa using hw 0 r rfl, ?_⟩
  intro i s hs
  simpa only [List.take_succ_cons, List.append_assoc, List.singleton_append] using
    hw (i + 1) s hs

omit [Nonempty A] [Nonempty B] in
private theorem rebaseMin {σ : MinPolicy A B} {h w : List (A × B)}
    (hw : FollowsMin σ h w) :
    FollowsMin (fun u => σ (h ++ u)) [] w :=
  fun i r hr => by simpa using hw i r hr

omit [Nonempty A] [Nonempty B] in
private theorem rebaseMax {τ : MaxPolicy A B} {h w : List (A × B)}
    (hw : FollowsMax τ h w) :
    FollowsMax (fun u a => τ (h ++ u) a) [] w :=
  fun i r hr => by simpa using hw i r hr

/-- A finite ordered game admits pure minimizer policies approaching its value. -/
theorem minPolicy_exists {n : ℕ} {f : List (A × B) → ℝ} {lo hi ε : ℝ}
    (hf : BoundedAt n f lo hi) (hε : 0 < ε) :
    ∃ σ : MinPolicy A B, ∀ w, w.length = n → FollowsMin σ [] w →
      f w ≤ value A B n f + ε := by
  classical
  induction n generalizing f ε with
  | zero =>
    refine ⟨fun _ => Classical.choice ‹Nonempty A›, ?_⟩
    intro w hw _
    rw [List.length_eq_zero_iff.mp hw]
    change f [] ≤ f [] + ε
    linarith
  | succ n ih =>
    let g (a : A) (b : B) := value A B n (fun w => f ((a, b) :: w))
    have hu (a : A) : BddAbove (range (g a)) :=
      ⟨hi, by rintro _ ⟨b, rfl⟩; exact (value_bounds (hf.tail a b)).2⟩
    have hv : BddBelow (range fun a : A => ⨆ b : B, g a b) := by
      refine ⟨lo, ?_⟩
      rintro _ ⟨a, rfl⟩
      exact le_ciSup_of_le (hu a) (Classical.choice ‹Nonempty B›)
        (value_bounds (hf.tail a _)).1
    have hcut : (⨅ a : A, ⨆ b : B, g a b) <
        (⨅ a : A, ⨆ b : B, g a b) + ε / 2 := by linarith
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_lt_of_csInf_lt
      (range_nonempty (fun a : A => ⨆ b : B, g a b)) hcut
    have hcont (b : B) := ih (hf.tail a b) (show 0 < ε / 2 by positivity)
    choose σ hσ using hcont
    let strategy : MinPolicy A B := fun h =>
      match h with
      | [] => a
      | r :: w => σ r.2 w
    refine ⟨strategy, ?_⟩
    intro w hw hwσ
    cases w with
    | nil => simp at hw
    | cons r w =>
      obtain ⟨hhead, htail⟩ := followMin_cons hwσ
      have hfirst : r.1 = a := hhead
      have hlen : w.length = n := by simpa using hw
      have hnext : FollowsMin (σ r.2) [] w := rebaseMin htail
      have hround : r = (a, r.2) := Prod.ext hfirst rfl
      have hpay := hσ r.2 w hlen hnext
      have hsup := le_ciSup (hu a) r.2
      rw [hround]
      change f ((a, r.2) :: w) ≤ (⨅ a : A, ⨆ b : B, g a b) + ε
      linarith

/-- The maximizer's finite policy can depend on the minimizer's current move. -/
theorem maxPolicy_exists {n : ℕ} {f : List (A × B) → ℝ} {lo hi ε : ℝ}
    (hf : BoundedAt n f lo hi) (hε : 0 < ε) :
    ∃ τ : MaxPolicy A B, ∀ w, w.length = n → FollowsMax τ [] w →
      value A B n f - ε ≤ f w := by
  classical
  induction n generalizing f ε with
  | zero =>
    refine ⟨fun _ _ => Classical.choice ‹Nonempty B›, ?_⟩
    intro w hw _
    rw [List.length_eq_zero_iff.mp hw]
    change f [] - ε ≤ f []
    linarith
  | succ n ih =>
    let g (a : A) (b : B) := value A B n (fun w => f ((a, b) :: w))
    have hu (a : A) : BddAbove (range (g a)) :=
      ⟨hi, by rintro _ ⟨b, rfl⟩; exact (value_bounds (hf.tail a b)).2⟩
    have hv : BddBelow (range fun a : A => ⨆ b : B, g a b) := by
      refine ⟨lo, ?_⟩
      rintro _ ⟨a, rfl⟩
      exact le_ciSup_of_le (hu a) (Classical.choice ‹Nonempty B›)
        (value_bounds (hf.tail a _)).1
    have hchoose (a : A) : ∃ b : B, (⨆ b : B, g a b) - ε / 2 < g a b := by
      have hcut : (⨆ b : B, g a b) - ε / 2 < (⨆ b : B, g a b) := by linarith
      obtain ⟨_, ⟨b, rfl⟩, hb⟩ := exists_lt_of_lt_csSup (range_nonempty (g a)) hcut
      exact ⟨b, hb⟩
    choose pick hpick using hchoose
    have hcont (a : A) (b : B) := ih (hf.tail a b) (show 0 < ε / 2 by positivity)
    choose τ hτ using hcont
    let strategy : MaxPolicy A B := fun h a =>
      match h with
      | [] => pick a
      | r :: w => τ r.1 r.2 w a
    refine ⟨strategy, ?_⟩
    intro w hw hwτ
    cases w with
    | nil => simp at hw
    | cons r w =>
      obtain ⟨hhead, htail⟩ := followMax_cons hwτ
      have hfirst : r.2 = pick r.1 := hhead
      have hlen : w.length = n := by simpa using hw
      have hnext : FollowsMax (τ r.1 r.2) [] w := rebaseMax htail
      have hpay := hτ r.1 r.2 w hlen hnext
      have hsup := ciInf_le hv r.1
      have hstep := hpick r.1
      change (⨅ a : A, ⨆ b : B, g a b) - ε ≤ f (r :: w)
      have hround : (r.1, r.2) = r := rfl
      rw [hround] at hpay
      change g r.1 r.2 - ε / 2 ≤ f (r :: w) at hpay
      rw [← hfirst] at hstep
      linarith

theorem value_add_const {n : ℕ} {f : List (A × B) → ℝ} {lo hi : ℝ}
    (hf : BoundedAt n f lo hi) (c : ℝ) :
    value A B n (fun w => f w + c) = value A B n f + c := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    let g (a : A) (b : B) := value A B n (fun w => f ((a, b) :: w))
    have hu (a : A) : BddAbove (range (g a)) :=
      ⟨hi, by rintro _ ⟨b, rfl⟩; exact (value_bounds (hf.tail a b)).2⟩
    have hl : BddBelow (range fun a : A => ⨆ b : B, g a b) :=
      ⟨lo, by rintro _ ⟨a, rfl⟩
              exact le_ciSup_of_le (hu a) (Classical.choice ‹Nonempty B›)
                (value_bounds (hf.tail a _)).1⟩
    change (⨅ a : A, ⨆ b : B,
      value A B n (fun w => f ((a, b) :: w) + c)) = (⨅ a : A, ⨆ b : B, g a b) + c
    simp_rw [fun a b => ih (hf.tail a b)]
    calc
      (⨅ a : A, ⨆ b : B, g a b + c) =
          ⨅ a : A, (⨆ b : B, g a b) + c := by
        congr with a
        exact ((OrderIso.addRight c).map_ciSup (hu a)).symm
      _ = _ := ((OrderIso.addRight c).map_ciInf hl).symm

theorem value_compose (m n : ℕ) (f : List (A × B) → ℝ) :
    value A B (m + n) f =
      value A B m (fun u => value A B n (fun w => f (u ++ w))) := by
  induction m generalizing f with
  | zero => simp [value]
  | succ m ih =>
    rw [Nat.succ_add]
    change (⨅ a : A, ⨆ b : B, value A B (m + n) (fun w => f ((a, b) :: w))) =
      (⨅ a : A, ⨆ b : B, value A B m (fun u =>
        value A B n (fun w => f (((a, b) :: u) ++ w))))
    simp only [ih, List.cons_append]

theorem value_append_add {m n : ℕ} {f g : List (A × B) → ℝ}
    {l₁ u₁ l₂ u₂ : ℝ} (hf : BoundedAt m f l₁ u₁) (hg : BoundedAt n g l₂ u₂) :
    value A B (m + n) (fun w => f (w.take m) + g (w.drop m)) =
      value A B m f + value A B n g := by
  rw [value_compose]
  have htail (u : List (A × B)) (hu : u.length = m) :
      value A B n (fun w => f ((u ++ w).take m) + g ((u ++ w).drop m)) =
      f u + value A B n g := by
    rw [← hu]
    simp only [List.take_append_length, List.drop_append_length]
    simpa only [add_comm] using value_add_const hg (f u)
  have hbound : BoundedAt m
      (fun u => value A B n (fun w => f ((u ++ w).take m) + g ((u ++ w).drop m)))
      (l₁ + l₂) (u₁ + u₂) := by
    intro u hu
    dsimp only
    rw [htail u hu]
    exact ⟨add_le_add (hf u hu).1 (value_bounds hg).1,
      add_le_add (hf u hu).2 (value_bounds hg).2⟩
  have hsum : BoundedAt m (fun u => f u + value A B n g) (l₁ + l₂) (u₁ + u₂) :=
    fun u hu => ⟨add_le_add (hf u hu).1 (value_bounds hg).1,
      add_le_add (hf u hu).2 (value_bounds hg).2⟩
  rw [← value_add_const hf (value A B n g)]
  exact le_antisymm (value_mono hbound hsum (fun u hu => (htail u hu).le))
    (value_mono hsum hbound (fun u hu => (htail u hu).ge))


end

end DominatedMatrixGames
