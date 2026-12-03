import D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalOrbitalRefutation

/-! The finite refutation's graph and invariant readouts. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalOrbitalRefutation

open _root_.D5.S3.Combinatorics.Graph.Chromatic
open GerlingMultiorbitalCompletenessRefutation

open GerlingMultiorbitalOrbitalRefutation (counterexample orbital)

example :
    (graph counterexample.first.edges).Connected ∧
    (graph counterexample.second.edges).Connected ∧
    ¬ ActionIso counterexample.first counterexample.second := by
  rw [counterexample.first_star, counterexample.second_star]
  exact ⟨SimpleGraph.connected_starGraph 0, SimpleGraph.connected_starGraph 0,
    counterexample.nonisomorphic⟩

example :
    multiorbital counterexample.first = multiorbital counterexample.second ∧
    evaluate 2 0 (orbital counterexample.first) -
      evaluate 2 0 (orbital counterexample.second) = -1711276032 :=
  ⟨counterexample.multiorbital_eq, counterexample.orbital_gap⟩

end Reg.D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalOrbitalRefutation
