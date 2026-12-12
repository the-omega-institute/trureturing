import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.LadderCut.BipartiteLadderCircles

/-!
The complete source telescope has a witness-valued dependent readout.
The resulting witness is constant on the target-point fiber. This prevents
this readout from satisfying observational dependence.
-/

open _root_.BipartiteLadder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.FiniteSimplicialJoin (Space)
open scoped ContinuousMap

namespace Reg.D5.S3.Combinatorics.Graph.LadderCut.BipartiteLadderCircles

private structure Parameters where
  n : ℕ
  large : 5 ≤ n
  twisted : Bool
  allowed : Allowed n twisted

private abbrev Witness (p : Parameters) :=
  Space (sourceCut p.n p.large p.twisted) ≃ₕ (Circle ⊕ Circle)

private abbrev signature : Signature where
  Params := Parameters
  State _ := Circle ⊕ Circle
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Option (Witness p)
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def actual : Realization signature :=
  realize signature (fun _ p _ => some (Classical.choice (result p.n p.large p.twisted p.allowed)))
    (fun e => nomatch e)

private def missing : Realization signature :=
  realize signature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ p x, ∃ w, R.readout () p x = some w

private theorem source_bridge :
    (∀ n (hn : 5 ≤ n) twisted, Allowed n twisted →
      Nonempty (Space (sourceCut n hn twisted) ≃ₕ (Circle ⊕ Circle))) ↔ arena.Law actual := by
  constructor
  · intro _ p x
    exact ⟨Classical.choice (result p.n p.large p.twisted p.allowed), rfl⟩
  · intro h n hn twisted ha
    obtain ⟨w, _⟩ := h ⟨n, hn, twisted, ha⟩ (Sum.inl 1)
    exact ⟨w⟩

private theorem missing_law : ¬ arena.Law missing := by
  intro h
  obtain ⟨w, hw⟩ := h ⟨5, by decide, true, by rfl⟩ (Sum.inl 1)
  cases hw

private theorem witness_variation : Variation arena actual :=
  ⟨source_bridge.mp result, missing, missing_law⟩

private theorem witness_sensitivity : Sensitivity arena actual := by
  refine ⟨?_, fun i => nomatch i⟩
  intro i
  exact ⟨missing, fun j h => (h (Subsingleton.elim j i)).elim, rfl, missing_law⟩

/-- Choosing an entire witness has no point-sensitive output. An enrolled
source-bound readout must expose an observation in the existential witness. -/
theorem witness_readout_lacks_observational_dependence :
    ¬ ObservationalDependence signature actual := by
  intro h
  obtain ⟨p, x, y, hne⟩ := h ()
  exact hne rfl

end Reg.D5.S3.Combinatorics.Graph.LadderCut.BipartiteLadderCircles
