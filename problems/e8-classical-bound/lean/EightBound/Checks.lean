import EightBound.Tables

/-! # Kernel checks of the tables -/

set_option autoImplicit false

namespace EightBound

open Matrix

theorem number_idx : ∀ n : Fin 120, number (idx n) = n.1 := by decide +kernel

theorem cart_symm : ∀ i j, entry i j = entry j i := by decide +kernel

theorem entry_diag : ∀ i, entry i i = 2 := by decide +kernel

theorem entry_off : ∀ i j, i = j ∨ entry i j = -1 ∨ entry i j = 0 := by decide +kernel

/-- The node number three is the only node of the diagram with three neighbours. -/
theorem degree : ∀ i, i = 3 ∨ (Finset.univ.filter fun j => entry i j = -1).card ≤ 2 := by
  decide +kernel

/-- The coordinates of the roots through the simple roots. -/
theorem root_idx : ∀ (n : Fin 120) (c : Fin 8),
    root (idx n) c = ∑ i, cz n i * simple i c := by decide +kernel

theorem simple_dot : ∀ i j, ∑ c, simple i c * simple j c = 4 * entry i j := by decide +kernel

theorem cz_sig : ∀ i j, cz (sig i) j = if j = i then 1 else 0 := by decide +kernel

/-- The products of the root `l` with the simple roots. -/
def lab (l : Fin 120) (i : Fin 8) : ℤ := ∑ j, entry i j * cz l j

theorem lab_sig : ∀ i, lab (sig i) i = 2 := by decide +kernel

theorem lab_values : ∀ (i : Fin 8) (l : Fin 120),
    l = sig i ∨ lab l i = -1 ∨ lab l i = 0 ∨ lab l i = 1 := by decide +kernel

theorem perm_perm : ∀ (i : Fin 8) (l : Fin 120), perm i (perm i l) = l := by decide +kernel

theorem perm_sig : ∀ i, perm i (sig i) = sig i := by decide +kernel

/-- The reflections of the roots. -/
theorem cz_perm : ∀ (i : Fin 8) (l : Fin 120), l = sig i ∨ ∀ j,
    cz (perm i l) j = cz l j - if j = i then lab l i else 0 := by decide +kernel

theorem norm_root : ∀ l, ∑ i, cz l i * lab l i = 2 := by decide +kernel

theorem sum_lab : ∀ i, ∑ l, lab l i = 2 := by decide +kernel

theorem sum_cz_even : ∀ i, 2 ∣ ∑ l, cz l i := by decide +kernel

theorem sum_ht : ∑ l, ht l = 1240 := by decide +kernel

/-- The second moments of the coordinates. -/
theorem root_frame : ∀ c d, ∑ n, root (idx n) c * root (idx n) d = if c = d then 120 else 0 := by
  decide +kernel

end EightBound
