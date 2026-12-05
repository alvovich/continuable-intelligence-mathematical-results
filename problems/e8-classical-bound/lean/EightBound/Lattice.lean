import EightBound.Checks

/-! # The root lattice, flips and reflections -/

set_option autoImplicit false

namespace EightBound

open Matrix

/-- The bilinear form of the root lattice. -/
def B (x y : Fin 8 → ℤ) : ℤ := x ⬝ᵥ (cart *ᵥ y)

theorem B_comm (x y : Fin 8 → ℤ) : B x y = B y x := by
  have h : cartᵀ = cart := by
    ext i j
    exact cart_symm j i
  rw [B, B, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h, dotProduct_comm]

theorem B_add_left (x y z : Fin 8 → ℤ) : B (x + y) z = B x z + B y z := add_dotProduct _ _ _

theorem B_sub_left (x y z : Fin 8 → ℤ) : B (x - y) z = B x z - B y z := sub_dotProduct _ _ _

theorem B_smul_left (k : ℤ) (x y : Fin 8 → ℤ) : B (k • x) y = k * B x y := by
  rw [B, smul_dotProduct, smul_eq_mul]
  rfl

theorem B_add_right (x y z : Fin 8 → ℤ) : B x (y + z) = B x y + B x z := by
  rw [B_comm, B_add_left, B_comm y, B_comm z]

theorem B_sub_right (x y z : Fin 8 → ℤ) : B x (y - z) = B x y - B x z := by
  rw [B_comm, B_sub_left, B_comm y, B_comm z]

theorem B_smul_right (k : ℤ) (x y : Fin 8 → ℤ) : B x (k • y) = k * B x y := by
  rw [B_comm, B_smul_left, B_comm y]

theorem B_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 8 → ℤ) (y : Fin 8 → ℤ) :
    B (∑ l ∈ s, f l) y = ∑ l ∈ s, B (f l) y := sum_dotProduct _ _ _

/-- The products with the simple roots. -/
def pr (y : Fin 8 → ℤ) : Fin 8 → ℤ := cart *ᵥ y

theorem pr_apply (y : Fin 8 → ℤ) (i : Fin 8) : pr y i = ∑ j, cart i j * y j := rfl

theorem B_eq (x y : Fin 8 → ℤ) : B x y = ∑ i, x i * pr y i := rfl

theorem pr_cz (l : Fin 120) (i : Fin 8) : pr (cz l) i = lab l i := rfl

theorem B_single (i : Fin 8) (y : Fin 8 → ℤ) : B (Pi.single i 1) y = pr y i := by
  rw [B, single_one_dotProduct]
  rfl

theorem B_root (l : Fin 120) : B (cz l) (cz l) = 2 := norm_root l

/-- The reflection of the simple root `i`. -/
def refl (i : Fin 8) (y : Fin 8 → ℤ) : Fin 8 → ℤ := y - pr y i • Pi.single i 1

theorem pr_single (i : Fin 8) : pr (Pi.single i 1) i = 2 := by
  have h : (Pi.single i 1 : Fin 8 → ℤ) = cz (sig i) := by
    funext j
    rw [cz_sig, Pi.single_apply]
  rw [h, pr_cz, lab_sig]

theorem B_refl (i : Fin 8) (x y : Fin 8 → ℤ) : B (refl i x) y = B x (refl i y) := by
  rw [refl, refl, B_sub_left, B_sub_right, B_smul_left, B_smul_right, B_single,
    B_comm x (Pi.single i 1), B_single]
  ring

theorem refl_refl (i : Fin 8) (y : Fin 8 → ℤ) : refl i (refl i y) = y := by
  have h : pr (refl i y) i = -pr y i := by
    rw [refl, pr, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h2 := pr_single i
    rw [pr] at h2
    have h3 : (cart *ᵥ y) i = pr y i := rfl
    rw [h2, h3]
    ring
  rw [refl, h, refl]
  simp

/-- The sign of the reflected root. -/
def eps (i : Fin 8) (l : Fin 120) : ℤ := if l = sig i then -1 else 1

theorem eps_mul (i : Fin 8) (l : Fin 120) : eps i l * eps i l = 1 := by
  unfold eps
  split_ifs <;> norm_num

theorem perm_eq_sig (i : Fin 8) (l : Fin 120) : perm i l = sig i ↔ l = sig i := by
  constructor
  · intro h
    have h1 := perm_perm i l
    rw [h, perm_sig] at h1
    exact h1.symm
  · rintro rfl
    exact perm_sig i

theorem eps_perm (i : Fin 8) (l : Fin 120) : eps i (perm i l) = eps i l := by
  unfold eps
  simp only [perm_eq_sig]

theorem refl_cz (i : Fin 8) (l : Fin 120) : refl i (cz l) = eps i l • cz (perm i l) := by
  funext j
  rw [refl, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Pi.single_apply,
    pr_cz, eps]
  by_cases hl : l = sig i
  · rw [if_pos hl, hl, perm_sig, lab_sig, cz_sig]
    split_ifs <;> norm_num
  · rw [if_neg hl, (cz_perm i l).resolve_left hl j]
    split_ifs <;> ring

theorem lab_perm (i : Fin 8) (l : Fin 120) (hl : l ≠ sig i) : lab (perm i l) i = -lab l i := by
  have h1 := refl_cz i l
  rw [eps, if_neg hl, one_smul] at h1
  rw [← pr_cz, ← h1, ← B_single, ← B_refl, B_comm]
  have h2 : refl i (Pi.single i 1) = -Pi.single i 1 := by
    rw [refl, pr_single]
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  rw [h2, ← pr_cz, ← B_single, B_comm, ← neg_one_smul ℤ (Pi.single i 1), B_smul_left]
  ring

/-- The permutation as an equivalence. -/
def permE (i : Fin 8) : Equiv.Perm (Fin 120) :=
  ⟨perm i, perm i, perm_perm i, perm_perm i⟩

/-! ### Vectors of values -/

/-- Values `-1`, `0`, `1`. -/
def IsT (u : Fin 120 → ℤ) : Prop := ∀ l, u l = -1 ∨ u l = 0 ∨ u l = 1

/-- The combination of the roots. -/
def tau (u : Fin 120 → ℤ) : Fin 8 → ℤ := ∑ l, u l • cz l

/-- The product of `tau` with the root `l`. -/
def p (u : Fin 120 → ℤ) (l : Fin 120) : ℤ := B (cz l) (tau u)

/-- Six times the value, up to a constant. -/
def g (u : Fin 120 → ℤ) : ℤ := 3 * B (tau u) (tau u) + 26 * ∑ l, (1 - u l ^ 2)

theorem sum_update {M : Type*} [AddCommGroup M] (u : Fin 120 → ℤ) (l : Fin 120) (e : ℤ)
    (f : Fin 120 → ℤ → M) :
    ∑ m, f m (Function.update u l e m) = ∑ m, f m (u m) + (f l e - f l (u l)) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l),
    ← Finset.add_sum_erase Finset.univ (fun m => f m (u m)) (Finset.mem_univ l),
    Function.update_self]
  have h : ∑ m ∈ Finset.univ.erase l, f m (Function.update u l e m) =
      ∑ m ∈ Finset.univ.erase l, f m (u m) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  rw [h]
  abel

theorem tau_update (u : Fin 120 → ℤ) (l : Fin 120) (e : ℤ) :
    tau (Function.update u l e) = tau u + (e - u l) • cz l := by
  rw [tau, sum_update u l e fun m x => x • cz m, sub_smul]
  rfl

/-- **Flips.** -/
theorem g_update (u : Fin 120 → ℤ) (l : Fin 120) (e : ℤ) :
    g (Function.update u l e) =
      g u + 6 * (e - u l) * p u l + 6 * (e - u l) ^ 2 + 26 * (u l ^ 2 - e ^ 2) := by
  rw [g, g, tau_update, sum_update u l e fun _ x => 1 - x ^ 2, B_add_left, B_add_right, B_add_right,
    B_smul_left, B_smul_left, B_smul_right, B_smul_right, B_root, B_comm (tau u) (cz l), p]
  ring

theorem p_update (u : Fin 120 → ℤ) (l : Fin 120) (e : ℤ) :
    p (Function.update u l e) l = p u l + 2 * (e - u l) := by
  rw [p, tau_update, B_add_right, B_smul_right, B_root, p]
  ring

theorem IsT.update {u : Fin 120 → ℤ} (hu : IsT u) (l : Fin 120) {e : ℤ}
    (he : e = -1 ∨ e = 0 ∨ e = 1) : IsT (Function.update u l e) := by
  intro m
  by_cases h : m = l
  · subst h
    rw [Function.update_self]
    exact he
  · rw [Function.update_of_ne h]
    exact hu m

/-- The reflected vector of values. -/
def act (i : Fin 8) (u : Fin 120 → ℤ) (l : Fin 120) : ℤ := eps i l * u (perm i l)

theorem IsT.act {u : Fin 120 → ℤ} (hu : IsT u) (i : Fin 8) : IsT (act i u) := by
  intro l
  unfold EightBound.act eps
  rcases hu (perm i l) with h | h | h <;> rw [h] <;> split_ifs <;> norm_num

theorem refl_sum {ι : Type*} (s : Finset ι) (i : Fin 8) (f : ι → Fin 8 → ℤ) :
    refl i (∑ l ∈ s, f l) = ∑ l ∈ s, refl i (f l) := by
  simp only [refl, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [pr, Matrix.mulVec_sum, Finset.sum_apply]
  rfl

theorem refl_smul (i : Fin 8) (k : ℤ) (y : Fin 8 → ℤ) : refl i (k • y) = k • refl i y := by
  rw [refl, refl, pr, Matrix.mulVec_smul, Pi.smul_apply, smul_sub, smul_assoc]
  rfl

theorem tau_act (i : Fin 8) (u : Fin 120 → ℤ) : tau (act i u) = refl i (tau u) := by
  rw [tau, tau, refl_sum, ← Equiv.sum_comp (permE i)]
  refine Finset.sum_congr rfl fun l _ => ?_
  change (eps i (perm i l) * u (perm i (perm i l))) • cz (perm i l) = _
  rw [perm_perm, eps_perm, refl_smul, refl_cz, smul_smul, mul_comm]

theorem p_act (i : Fin 8) (u : Fin 120 → ℤ) (l : Fin 120) :
    p (act i u) l = eps i l * p u (perm i l) := by
  rw [p, tau_act, ← B_refl, refl_cz, B_smul_left, p]

theorem norm_act (i : Fin 8) (u : Fin 120 → ℤ) :
    B (tau (act i u)) (tau (act i u)) = B (tau u) (tau u) := by
  rw [tau_act, B_refl, refl_refl]

theorem g_act (i : Fin 8) (u : Fin 120 → ℤ) : g (act i u) = g u := by
  rw [g, g, norm_act, ← Equiv.sum_comp (permE i) fun l => 1 - act i u l ^ 2]
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  change 1 - (eps i (perm i l) * u (perm i (perm i l))) ^ 2 = _
  rw [perm_perm, mul_pow, pow_two (eps _ _), eps_mul, one_mul]

/-- The sum of the coordinates of `tau`: its product with the half sum of the positive roots. -/
def height (u : Fin 120 → ℤ) : ℤ := ∑ j, tau u j

theorem height_act (i : Fin 8) (u : Fin 120 → ℤ) :
    height (act i u) = height u - pr (tau u) i := by
  rw [height, tau_act, refl]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_pi_single']
  simp [height]

/-! ### Coordinates -/

/-- The doubled coordinates of a lattice vector. -/
def coord (y : Fin 8 → ℤ) (c : Fin 8) : ℤ := ∑ i, y i * simple i c

theorem four_B (x y : Fin 8 → ℤ) : 4 * B x y = ∑ c, coord x c * coord y c := by
  have h1 : ∀ c, coord x c * coord y c = ∑ i, ∑ j, x i * y j * (simple i c * simple j c) := by
    intro c
    rw [coord, coord, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h1]
  rw [Finset.sum_comm, B_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, pr_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, simple_dot]
  change 4 * (x i * (entry i j * y j)) = _
  ring

end EightBound
