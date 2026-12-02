import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

namespace PassiveProjectionProducts

/-- Strict partitions with both endpoints represented in the type. -/
inductive Partition : ℝ → ℝ → Type
  | point (a : ℝ) : Partition a a
  | step {a b c : ℝ} (h : a < b) (tail : Partition b c) : Partition a c

namespace Partition

noncomputable def nodes {a b : ℝ} (p : Partition a b) : List ℝ :=
  Partition.rec (motive := fun _ _ _ => List ℝ)
    (fun x => [x]) (fun {x _ _} _ _ nodes => x :: nodes) p

noncomputable def energy (f : ℝ → ℝ) {a b : ℝ} (p : Partition a b) : ℝ :=
  Partition.rec (motive := fun _ _ _ => ℝ) (fun _ => 0)
    (fun {x y _} _ _ energy => (f y - f x) ^ 2 + energy) p

noncomputable def cosine (f : ℝ → ℝ) {a b : ℝ} (p : Partition a b) : ℝ :=
  Partition.rec (motive := fun _ _ _ => ℝ) (fun _ => 1)
    (fun {x y _} _ _ cosine => Real.cos (f y - f x) * cosine) p

noncomputable def append {a b c : ℝ} (p : Partition a b) (q : Partition b c) : Partition a c :=
  Partition.rec (motive := fun x y _ => Partition y c → Partition x c)
    (fun _ q => q) (fun h _ append q => .step h (append q)) p q

@[simp]
theorem nodes_point (a : ℝ) : (point a).nodes = [a] := rfl

@[simp]
theorem nodes_step {a b c : ℝ} (h : a < b) (p : Partition b c) :
    (step h p).nodes = a :: p.nodes := rfl

@[simp]
theorem energy_point (f : ℝ → ℝ) (a : ℝ) : (point a).energy f = 0 := rfl

@[simp]
theorem energy_step (f : ℝ → ℝ) {a b c : ℝ} (h : a < b) (p : Partition b c) :
    (step h p).energy f = (f b - f a) ^ 2 + p.energy f := rfl

@[simp]
theorem cosine_point (f : ℝ → ℝ) (a : ℝ) : (point a).cosine f = 1 := rfl

@[simp]
theorem cosine_step (f : ℝ → ℝ) {a b c : ℝ} (h : a < b) (p : Partition b c) :
    (step h p).cosine f = Real.cos (f b - f a) * p.cosine f := rfl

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

theorem cosine_append (f : ℝ → ℝ) {a b c : ℝ} (p : Partition a b) (q : Partition b c) :
    (p.append q).cosine f = p.cosine f * q.cosine f := by
  induction p with
  | point => simp
  | step h tail ih => rw [append_step, cosine_step, cosine_step, ih, mul_assoc]

theorem energy_append (f : ℝ → ℝ) {a b c : ℝ} (p : Partition a b) (q : Partition b c) :
    (p.append q).energy f = p.energy f + q.energy f := by
  induction p with
  | point => simp
  | step h tail ih => rw [append_step, energy_step, energy_step, ih, add_assoc]

theorem le_right {a b : ℝ} (p : Partition a b) : a ≤ b := by
  induction p with
  | point => exact le_rfl
  | step h tail ih => exact h.le.trans ih

theorem energy_nonneg (f : ℝ → ℝ) {a b : ℝ} (p : Partition a b) : 0 ≤ p.energy f := by
  induction p with
  | point => simp
  | step h tail ih => rw [energy_step]; positivity

theorem abs_cosine_le_one (f : ℝ → ℝ) {a b : ℝ} (p : Partition a b) : |p.cosine f| ≤ 1 := by
  induction p with
  | point => simp
  | step h tail ih =>
    rw [cosine_step, abs_mul]
    exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) ih

theorem abs_cosine_sub_one_le (f : ℝ → ℝ) {a b : ℝ} (p : Partition a b) :
    |p.cosine f - 1| ≤ p.energy f / 2 := by
  induction p with
  | point => simp
  | @step x y z h tail ih =>
    let d := f y - f x
    let u := tail.cosine f
    have hcos : |Real.cos d - 1| ≤ d ^ 2 / 2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
      linarith [Real.one_sub_sq_div_two_le_cos (x := d)]
    calc
      |(.step h tail : Partition x z).cosine f - 1|
          = |Real.cos d * (u - 1) + (Real.cos d - 1)| := by
              congr 1
              change Real.cos d * u - 1 = _
              ring
      _ ≤ |Real.cos d * (u - 1)| + |Real.cos d - 1| := abs_add_le _ _
      _ ≤ 1 * (tail.energy f / 2) + d ^ 2 / 2 := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul (Real.abs_cos_le_one _) ih (abs_nonneg _) zero_le_one) hcos
      _ = (.step h tail : Partition x z).energy f / 2 := by simp [d]; ring

theorem abs_cosine_le_exp (f : ℝ → ℝ) {a b : ℝ} (p : Partition a b)
    (hf : ∀ x ∈ Set.Icc a b, |f x| ≤ 1 / 4) :
    |p.cosine f| ≤ Real.exp (-(2 / Real.pi ^ 2) * p.energy f) := by
  induction p with
  | point => simp
  | @step x y z h tail ih =>
    let d := f y - f x
    have hd : |d| ≤ 1 / 2 := calc
      |d| ≤ |f y| + |f x| := abs_sub _ _
      _ ≤ 1 / 2 := by
        have hy := hf y ⟨h.le, tail.le_right⟩
        have hx := hf x ⟨le_rfl, h.le.trans tail.le_right⟩
        linarith
    have hdpi : |d| ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hcd : 0 ≤ Real.cos d := Real.cos_nonneg_of_mem_Icc
      ⟨(abs_le.mp hdpi).1, (abs_le.mp hdpi).2⟩
    have hcos : |Real.cos d| ≤ Real.exp (-(2 / Real.pi ^ 2) * d ^ 2) := by
      rw [abs_of_nonneg hcd]
      have hπ : |d| ≤ Real.pi := by linarith [Real.pi_pos]
      calc
        Real.cos d ≤ 1 - 2 / Real.pi ^ 2 * d ^ 2 := Real.cos_le_one_sub_mul_cos_sq hπ
        _ = 1 + (-(2 / Real.pi ^ 2) * d ^ 2) := by ring
        _ ≤ Real.exp _ := by
          simpa only [add_comm] using Real.add_one_le_exp (-(2 / Real.pi ^ 2) * d ^ 2)
    have ht := ih (fun r hr => hf r ⟨h.le.trans hr.1, hr.2⟩)
    rw [cosine_step, abs_mul, energy_step, mul_add, Real.exp_add]
    exact mul_le_mul hcos ht (abs_nonneg _) (Real.exp_pos _).le

/-- A midpoint in the range, lying strictly between the time endpoints. -/
theorem exists_angle_midpoint {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a < b) (hne : f a ≠ f b) :
    ∃ c, a < c ∧ c < b ∧ f c = (f a + f b) / 2 := by
  have hfa : (f a + f b) / 2 ≠ f a := by intro he; apply hne; linarith
  have hfb : (f a + f b) / 2 ≠ f b := by intro he; apply hne; linarith
  have hmid : (f a + f b) / 2 ∈ Set.uIcc (f a) (f b) := by
    rcases le_total (f a) (f b) with h | h
    · rw [Set.uIcc_of_le h]; constructor <;> linarith
    · rw [Set.uIcc_of_ge h]; constructor <;> linarith
  obtain ⟨c, hc, he⟩ := (intermediate_value_uIcc (hf.continuousOn) hmid)
  rw [Set.uIcc_of_le hab.le] at hc
  exact ⟨c, lt_of_le_of_ne hc.1 (fun h => hfa (he.symm.trans (congrArg f h.symm))),
    lt_of_le_of_ne hc.2 (fun h => hfb (he.symm.trans (congrArg f h))), he⟩

theorem exists_edge_small_energy {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ)
    {a b : ℝ} (hab : a < b) :
    ∃ q : Partition a b, q.energy f ≤ (f b - f a) ^ 2 / 2 ^ n := by
  induction n generalizing a b with
  | zero => exact ⟨edge hab, by simp [edge]⟩
  | succ n ih =>
    by_cases he : f a = f b
    · exact ⟨edge hab, by simp [edge, he]⟩
    · obtain ⟨c, hac, hcb, hc⟩ := exists_angle_midpoint hf hab he
      obtain ⟨p, hp⟩ := ih hac
      obtain ⟨q, hq⟩ := ih hcb
      refine ⟨p.append q, ?_⟩
      rw [energy_append]
      calc
        p.energy f + q.energy f ≤ (f c - f a) ^ 2 / 2 ^ n + (f b - f c) ^ 2 / 2 ^ n :=
          add_le_add hp hq
        _ = (f b - f a) ^ 2 / 2 ^ (n + 1) := by rw [hc, pow_succ]; ring

/-- Every base partition has refinements with arbitrarily small quadratic variation. -/
theorem exists_refinement_small_energy {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ)
    {a b : ℝ} (p : Partition a b) :
    ∃ q : Partition a b, (∀ x ∈ p.nodes, x ∈ q.nodes) ∧ q.energy f ≤ p.energy f / 2 ^ n := by
  induction p with
  | point a => exact ⟨.point a, fun _ h => h, by simp⟩
  | @step x y z h tail ih =>
    obtain ⟨r, hr⟩ := exists_edge_small_energy hf n h
    obtain ⟨s, hs, he⟩ := ih
    refine ⟨r.append s, ?_, ?_⟩
    · intro t ht
      rw [nodes_step, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact (mem_append r s t).2 (Or.inl r.left_mem)
      · exact (mem_append r s t).2 (Or.inr (hs t ht))
    · rw [energy_append, energy_step, add_div]
      exact add_le_add hr he

end Partition
end PassiveProjectionProducts
