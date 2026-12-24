import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.EvenCycleDecomposition.DikoMazakQuestionOneCore
import Reg.Support.SingleDependentReadout

/-! Observing the normalized endpoint pair in the degree-dependent adjacency law. -/

namespace Reg.D5.S3.Combinatorics.Graph.EvenCycleDecomposition.DikoMazakQuestionOneCore

open _root_.D5.S3.Combinatorics.Graph.EvenCycleDecomposition.CycleColoring (Edge orderedEdge)
open _root_.D5.S3.Combinatorics.Graph.EvenCycleDecomposition.DikoMazakQuestionOneCore
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature :=
  Reg.Support.SingleDependentReadout.signature (Σ d : Degree, Vertex d)
    (fun p => Vertex p.1) (fun p => Edge (5 * p.1.width))

def actual : Realization signature :=
  realize signature (fun _ p v => orderedEdge p.2 v) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p _ => (p.2, p.2)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (d : Degree) (u v : Vertex d),
    (graph d).Adj u v ↔ R.readout () ⟨d, u⟩ v ∈ edges d

set_option maxRecDepth 8192 in
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  -- Vertex 2 is label 1 in slot 0 of the block containing center 0.
  let c : Vertex .six := center .six ⟨0, by decide⟩
  let v : Vertex .six := ⟨2, by decide⟩
  have hadj : (graph .six).Adj c v := by decide +kernel
  have hdiag : (c, c) ∈ edges .six := (h .six c v).mp hadj
  exact (lt_irrefl c) (normalized .six hdiag)

def family : Registration arena (type_of% (@adj_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨adj_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := by
    rintro ⟨⟩
    let c : Vertex .six := center .six ⟨0, by decide⟩
    let v : Vertex .six := ⟨2, by decide⟩
    refine ⟨⟨.six, c⟩, c, v, ?_⟩
    change orderedEdge c c ≠ orderedEdge c v
    decide

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@adj_iff) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.EvenCycleDecomposition.DikoMazakQuestionOneCore.adj_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.EvenCycleDecomposition.DikoMazakQuestionOneCore.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p v => orderedEdge p.2 v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.EvenCycleDecomposition.DikoMazakQuestionOneCore
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.EvenCycleDecomposition.DikoMazakQuestionOneCore
