import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingFixedReplacement

set_option autoImplicit false
noncomputable section

open Convexity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber (realizesCyclicRecord)
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingFixedReplacement
open _root_.D5.S3.Quantum.FiniteDimensional (bornProbability)
open _root_.D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation (bellProjector)
open _root_.D5.S3.Quantum.Information.PartialTraceMutualInformation (partialTraceLeft partialTraceRight)
open private PairMatrix OneQubitMatrix output from
  D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingFixedReplacement

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingFixedReplacement

abbrev replacementSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Fin 3) (fun _ => ℝ)

def replacementActual : Realization replacementSignature :=
  realize replacementSignature (fun _ _ k => positiveCycleReadout fixedReplacementChannel k)
    (fun e => nomatch e)

def replacementRejected : Realization replacementSignature :=
  realize replacementSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev replacementArena : Arena where
  signature := replacementSignature
  Law model := ∀ (p : StdSimplex ℝ (Fin 4)) (_ : ∀ i, p.weights i = 1 / 4) (k : Fin 3),
    let readout := model.readout () () k
    (∀ input : PairMatrix, output fixedReplacementChannel input =
      input.trace • CStarMatrix.ofMatrix.symm replacementDensity.1) ∧
    (∀ input : PairMatrix, input.trace = 1 →
      partialTraceLeft (output fixedReplacementChannel input) = (1 / 2 : ℂ) • (1 : OneQubitMatrix) ∧
      partialTraceRight (output fixedReplacementChannel input) = (1 / 2 : ℂ) • (1 : OneQubitMatrix) ∧
      ∀ a, (bornProbability (output fixedReplacementChannel input) (bellProjector a)).re = p.weights a) ∧
    readout = (![1, 1, -1] : Fin 3 → ℝ) k ∧
    IsLeast {e : ℝ | ∃ h table,
      realizesCyclicRecord false p.weights p.weights p.weights h table ∧
        ∀ a, |h a - positiveCycleReadout fixedReplacementChannel a| ≤ e} (2 / 3)

private def uniformLaw : StdSimplex ℝ (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm (fun _ => 1 / 4)
  nonneg := fun _ => by norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    norm_num [Fin.sum_univ_four]

private theorem uniform_weight (i : Fin 4) : uniformLaw.weights i = 1 / 4 := rfl

private theorem replacementRejectedLaw : ¬ replacementArena.Law replacementRejected := by
  intro h
  have hz := (h uniformLaw uniform_weight 0).2.2.1
  change (0 : ℝ) = 1 at hz
  norm_num at hz

private theorem replacementDependence :
    ObservationalDependence replacementSignature replacementActual := by
  intro role
  refine ⟨(), 0, 2, ?_⟩
  change positiveCycleReadout fixedReplacementChannel 0 ≠
    positiveCycleReadout fixedReplacementChannel 2
  rw [(fixed_replacement_cyclic_separation uniformLaw uniform_weight 0).2.2.1,
    (fixed_replacement_cyclic_separation uniformLaw uniform_weight 2).2.2.1]
  norm_num

def replacementSource :
    Registration replacementArena (type_of% @fixed_replacement_cyclic_separation) where
  actual := replacementActual
  bridge := Iff.rfl
  variation := ⟨@fixed_replacement_cyclic_separation, replacementRejected, replacementRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity replacementArena.Law
    replacementActual replacementRejected replacementRejectedLaw
  dependence := replacementDependence

def replacementRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@fixed_replacement_cyclic_separation) (Realization replacementSignature) Unit Unit := {
  unitName :=
    `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingFixedReplacement.replacementUnit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingFixedReplacement.replacementSource
  realizationSource := none
  generated := false
  arena := .source ⟨replacementArena⟩
  objectArena := .source ⟨replacementArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source replacementArena ⟨replacementSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize replacementSignature
    (fun _ _ k => positiveCycleReadout fixedReplacementChannel k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingFixedReplacement
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingFixedReplacement
