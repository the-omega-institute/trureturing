import D5.S3.Arith.PrimitiveRoot.SmallPrimes.NaturalBlocks01.Block136
import Reg.Support.BooleanChecker.Readout
import LeanInformationAuditInterface.Contract.Registration
/-! The source readout checks every natural row in the literal block. -/
set_option maxRecDepth 200000
set_option maxHeartbeats 0
noncomputable section
open _root_.D5.S3.Arith.PrimitiveRoot.SmallPrimes.StaticSupportProbe
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
namespace Reg.D5.S3.Arith.PrimitiveRoot.SmallPrimes.NaturalBlocks01.Block136
attribute [local irreducible] rawBlock rawChecks rowOK
abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => List RawRow) (fun _ => Bool)
def actual : Realization signature :=
  realize signature (fun _ _ xs => rawBlock packedSupport 4456451 16384 xs) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)
abbrev arena : Arena where
  signature := signature
  Law R := R.readout () () rows136 = true
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  change false = true at h
  cases h
private theorem empty_rejected : rawBlock packedSupport 4456451 16384 [] = false := by
  decide +kernel
def family : Registration arena (type_of% @checked136) where
  actual := actual
  bridge := Reg.Support.BooleanChecker.Readout.bridge
    (rawBlock packedSupport 4456451 16384) rows136
  variation := ⟨checked136, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := Reg.Support.BooleanChecker.Readout.dependence
    (rawBlock packedSupport 4456451 16384) rows136 [] checked136 empty_rejected
def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    checked136 (Realization signature) (List RawRow) Unit where
  unitName := `D5.S3.Arith.PrimitiveRoot.SmallPrimes.StaticSupportProbe.checked136.__information_unit
  realizationName := `Reg.D5.S3.Arith.PrimitiveRoot.SmallPrimes.NaturalBlocks01.Block136.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ xs => rawBlock packedSupport 4456451 16384 xs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.PrimitiveRoot.SmallPrimes.NaturalBlocks01.Block136
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms family
end Reg.D5.S3.Arith.PrimitiveRoot.SmallPrimes.NaturalBlocks01.Block136
