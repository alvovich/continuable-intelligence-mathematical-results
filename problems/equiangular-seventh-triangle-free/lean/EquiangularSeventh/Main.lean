import EquiangularSeventh.Bridge

/-!
# The theorem

`Statement` follows from `Unconnected.rung_statement` through the bridges of
`EquiangularSeventh.Bridge`.
-/

namespace EquiangularSeventh

/-- **Balla's bound for angle `1/7` in the triangle-free class.** -/
theorem main : Statement := by
  intro n d v hv ⟨σ, hs, hP, hc⟩
  exact Unconnected.rung_statement n d v ((isCode_iff v).1 hv)
    ⟨σ, hs, (perronCode_iff _).1 hP, (triFree_iff_cliqueFree _).2 hc⟩

end EquiangularSeventh
