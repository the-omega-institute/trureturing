import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne.MixedWordTrace
import Mathlib.Topology.Order.IntermediateValue
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne.MixedWordTrace
open _root_.D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne.MixedWordTrace
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

abbrev signature : Signature where
  Params := ℝ
  State _ := List Bool
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ t w => orderedTrace t w) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ t w => 1/t+t^(w.length+1)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ t : ℝ, 1 < t → t < 2 → t^3=t^2+t+1 →
    ∀ w : List Bool, false ∈ w → true ∈ w → R.readout () t w ≠ 1/t+t^(w.length+1)

private theorem actual_law : arena.Law actual := mixed_word_trace_ne_exponent_minus_one

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let f : ℝ → ℝ := fun t => t^3-t^2-t-1
  have hfc : Continuous f := by fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 2) := by norm_num [f]
  obtain ⟨t,ht,he⟩ := (Set.mem_image f _ _).mp
    (intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num) hfc.continuousOn hmem)
  have hc : t^3=t^2+t+1 := by dsimp [f] at he; linarith
  have h1 : 1 < t := lt_of_le_of_ne ht.1 (by intro h'; subst t; norm_num at hc)
  have h2 : t < 2 := lt_of_le_of_ne ht.2 (by intro h'; subst t; norm_num at hc)
  exact h t h1 h2 hc [false,true] (by simp) (by simp) rfl

private theorem sensitivity_proof : Sensitivity arena actual := by
  constructor
  · intro i
    refine ⟨rejected, ?_, rfl, rejected_law⟩
    intro j hji
    exact (hji (Subsingleton.elim _ _)).elim
  · intro i
    exact nomatch i

private theorem dependence_proof : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨2,[false,true],[false,false,true],?_⟩
  norm_num [actual,realize,orderedTrace,TribonacciEdgeWord.trace,TribonacciEdgeMany.pairs,
    TribonacciEdgeWord.raw,TribonacciEdgeMany.Mat.one,TribonacciEdgeMany.Mat.mul]

def source_registration : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨actual_law, rejected, rejected_law⟩
  sensitivity := sensitivity_proof
  dependence := dependence_proof

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne.MixedWordTrace.mixed_word_trace_ne_exponent_minus_one)
    (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne.MixedWordTrace.mixed_word_trace_ne_exponent_minus_one.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne.MixedWordTrace.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ t w => orderedTrace t w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne.MixedWordTrace
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne.MixedWordTrace
