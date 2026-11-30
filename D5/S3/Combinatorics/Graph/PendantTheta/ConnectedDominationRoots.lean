/- GID: D5/S3/Combinatorics/Graph/PendantTheta/ConnectedDominationRoots
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/PendantTheta/ConnectedDominationRoots
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Pendant theta root limits have an exact locus and an explicit nonreal arc. -/

import D5.S3.Combinatorics.Graph.PendantTheta.ConnectedSelections
import D5.S3.Combinatorics.Graph.PendantTheta.SelectionWeights
import D5.S3.Combinatorics.Graph.PendantTheta.RootLimits
import D5.S3.Combinatorics.Graph.PendantTheta.EquimodularArc

/-! Connected domination polynomial evaluations and root limits for pendant theta graphs. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.PendantTheta.ConnectedDominationRoots

open Filter
open scoped BigOperators Topology

/-- The ordinary connected domination polynomial evaluated by summing the weights of
actual vertex subsets whose induced graph is connected and which dominate the graph. -/
noncomputable def connectedDominationEval (n : ℕ) (z : ℂ) : ℂ := by
  classical
  exact ∑ S ∈ (Finset.univ : Finset (Vertex n)).powerset.filter IsConnectedDominatingSet,
    z ^ S.card

/-- A finite complex limit of roots taken at strictly increasing positive graph indices. -/
def IsRootLimit (z : ℂ) : Prop :=
  ∃ (indices : ℕ → ℕ) (roots : ℕ → ℂ), StrictMono indices ∧
    (∀ k, 0 < indices k) ∧ (∀ k, connectedDominationEval (indices k) (roots k) = 0) ∧
    Tendsto roots atTop (𝓝 z)

/-- The evaluation for every positive index, the exact finite root-limit locus, and
the explicit continuous injective arc of graph root limits above the real axis and
strictly outside the shifted unit circle. -/
theorem result :
    (∀ n : ℕ, 0 < n → ∀ z : ℂ, connectedDominationEval n z =
      z ^ 2 * (1 + z) ^ 2 * ((1 + z) ^ (2 * n) - (1 + 2 * z) ^ n)) ∧
    (∀ z : ℂ, IsRootLimit z ↔ z = -1 ∨ ‖1 + z‖ ^ 2 = ‖1 + 2 * z‖) ∧
    Continuous EquimodularArc.equimodularArc ∧
    Function.Injective EquimodularArc.equimodularArc ∧
    (∀ s, IsRootLimit (EquimodularArc.equimodularArc s) ∧
      0 < (EquimodularArc.equimodularArc s).im ∧
      1 < ‖1 + EquimodularArc.equimodularArc s‖) ∧
    ∃ s : Set.Icc (0 : ℝ) (1 / 2), (s : ℝ) ∈ Set.Ioo 0 (1 / 2) := by
  classical
  have evaluation (n : ℕ) (z : ℂ) :
      connectedDominationEval n z = RootLimits.rootValue n z := by
    refine Eq.trans ?_ (SelectionWeights.sum_selected_weights n z)
    unfold connectedDominationEval
    exact Finset.sum_congr (Finset.filter_congr (fun S _ => connected_dominating_iff S))
      (fun _ _ => rfl)
  have limits (z : ℂ) : IsRootLimit z ↔ z = -1 ∨ ‖1 + z‖ ^ 2 = ‖1 + 2 * z‖ := by
    rw [← RootLimits.root_limits_iff z]
    unfold IsRootLimit
    constructor
    · rintro ⟨indices, roots, mono, positive, zeros, convergence⟩
      exact ⟨indices, roots, mono, positive,
        fun k => (evaluation (indices k) (roots k)).symm.trans (zeros k),
        convergence⟩
    · rintro ⟨indices, roots, mono, positive, zeros, convergence⟩
      exact ⟨indices, roots, mono, positive,
        fun k => (evaluation (indices k) (roots k)).trans (zeros k),
        convergence⟩
  obtain ⟨continuous, injective, onLocus, interior⟩ := EquimodularArc.equimodular_arc_spec
  refine ⟨(fun n _ z => evaluation n z), limits, continuous, injective, ?_, interior⟩
  intro s
  obtain ⟨equimodular, aboveAxis, outsideCircle⟩ := onLocus s
  exact ⟨(limits _).mpr (Or.inr equimodular), aboveAxis, outsideCircle⟩

end D5.S3.Combinatorics.Graph.PendantTheta.ConnectedDominationRoots
