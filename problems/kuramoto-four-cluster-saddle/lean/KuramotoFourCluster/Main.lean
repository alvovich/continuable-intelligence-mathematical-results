import KuramotoFourCluster.Rigid
import KuramotoFourCluster.Sphere

set_option autoImplicit false

/-!
# The main theorem
-/

namespace KuramotoFourCluster

/-- The four clauses of `Statement`: `rigid_clause`, `taylor_clause`, `forms_clause`,
`sphere_clause`. -/
theorem main : Statement := by
  refine ⟨?_, ?_, forms_clause, ?_⟩
  · intro n G _ B h1 h2
    exact rigid_clause G B h1 h2
  · intro n G _ B h1 h2
    exact taylor_clause G B h1 h2
  · intro E _ _ hE l hl
    exact sphere_clause hE l hl

end KuramotoFourCluster
