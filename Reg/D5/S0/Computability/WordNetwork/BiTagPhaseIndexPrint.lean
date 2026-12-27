import D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
import Reg.Support.BiTagPhase.IndexLayout
import Reg.Support.BiTagPhase.IndexPrintReadouts
import Reg.Support.BiTagPhase.PhaseCounting
import Reg.Support.BiTagPhase.ScanEdges
import Reg.Support.BiTagPhase.TimedPrefixes
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagPhases

open _root_.D5.S0.Computability.WordNetwork
open BiTagInput
open _root_.D5.S0.Computability.WordNetwork.TerminalOnlyObstruction (afterMoves)
open _root_.D5.S0.Computability.WordNetwork.BiTagPhases
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

namespace IndexPrintReadouts

open PhaseCounting

namespace PrintZeroPairs

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@print_zero_pairs) (Realization moveAtFuel) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.print_zero_pairs.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.IndexPrintReadouts.PrintZeroPairs.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize moveAtFuel (fun _ fuel c => afterMoves fuel c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
    definition := none
    coordinates := #[6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PrintZeroPairs

namespace PrintSeparatedRun

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@print_separated_run) (Realization moveAtFuel) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.print_separated_run.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.IndexPrintReadouts.PrintSeparatedRun.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize moveAtFuel (fun _ fuel c => afterMoves fuel c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PrintSeparatedRun

namespace BeginSelectedPrint

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@begin_selected_print) (Realization moveAtFuel) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.begin_selected_print.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.IndexPrintReadouts.BeginSelectedPrint.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize moveAtFuel (fun _ fuel c => afterMoves fuel c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
    definition := none
    coordinates := #[5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BeginSelectedPrint

namespace HaltFromDividers

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@halt_from_dividers) (Realization runAtFuel) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.halt_from_dividers.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.IndexPrintReadouts.HaltFromDividers.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize runAtFuel (fun _ fuel c => Complexity.run biTagReference fuel c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
    definition := none
    coordinates := #[7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HaltFromDividers

namespace GreenCount

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@green_count) (Realization dividerCount) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.green_count.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.IndexPrintReadouts.GreenCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dividerCount (fun _ _ word => countDividers word) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GreenCount

namespace DividersCountAdd

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dividers_count_add) (Realization dividerCount) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.dividers_count_add.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.IndexPrintReadouts.DividersCountAdd.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dividerCount (fun _ _ word => countDividers word) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DividersCountAdd

namespace DividersCount

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dividers_count) (Realization dividerCount) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.dividers_count.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.IndexPrintReadouts.DividersCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dividerCount (fun _ _ word => countDividers word) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DividersCount

end IndexPrintReadouts

namespace IndexLayout

namespace CoveredLayout

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@covered_layout) (Realization coveredSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.covered_layout.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.IndexLayout.CoveredLayout.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coveredSignature (fun _ blocks used => covered used blocks) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CoveredLayout

namespace EvenBlocksJoin

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@evenBlocks_join) (Realization evenBlocksSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.evenBlocks_join.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.IndexLayout.EvenBlocksJoin.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize evenBlocksSignature (fun _ pair runs => evenBlocks pair.1 runs pair.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EvenBlocksJoin

namespace RestoredLeftJoin

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@restoredLeft_join) (Realization restoredPairSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.restoredLeft_join.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.IndexLayout.RestoredLeftJoin.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize restoredPairSignature (fun _ runs left => restoredLeft (runs.1 ++ runs.2) left) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RestoredLeftJoin

namespace IndexedMarks

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@indexedMarks) (Realization marksSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.indexedMarks.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.IndexLayout.IndexedMarks.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize marksSignature (fun _ _ marks => marks.map printLeftLetter) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IndexedMarks

namespace RestoredDividers

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@restored_dividers) (Realization restoredRowsSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.restored_dividers.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.IndexLayout.RestoredDividers.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize restoredRowsSignature (fun _ rows left => restoredLeft rows.reverse left) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RestoredDividers

end IndexLayout

namespace PhaseCounting

namespace LetterRuleDividers

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@aRule_dividers) (Realization dividerCount) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.aRule_dividers.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.PhaseCounting.LetterRuleDividers.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dividerCount (fun _ _ word => countDividers word) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LetterRuleDividers

namespace ActionRuleDividers

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actionRule_dividers) (Realization dividerCount) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.actionRule_dividers.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.PhaseCounting.ActionRuleDividers.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dividerCount (fun _ _ word => countDividers word) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ActionRuleDividers

namespace NonemptyCount

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nonempty_count) (Realization dividerCount) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.nonempty_count.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.PhaseCounting.NonemptyCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dividerCount (fun _ _ word => countDividers word) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NonemptyCount

end PhaseCounting

namespace ScanEdges

namespace SoundEdgeAppend

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@soundEdge_append) (Realization edgeSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.soundEdge_append.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.ScanEdges.SoundEdgeAppend.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize edgeSignature (fun _ _ word => @decide (soundEdge word) (edgeDecision word)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SoundEdgeAppend

namespace SoundEdgeCons

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@soundEdge_cons) (Realization edgeSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.soundEdge_cons.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.ScanEdges.SoundEdgeCons.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize edgeSignature (fun _ _ word => @decide (soundEdge word) (edgeDecision word)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SoundEdgeCons

namespace SoundEdgeZeros

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@soundEdge_zeros) (Realization edgeSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.soundEdge_zeros.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.ScanEdges.SoundEdgeZeros.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize edgeSignature (fun _ _ word => @decide (soundEdge word) (edgeDecision word)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SoundEdgeZeros

namespace SoundEdgePrintedMarks

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@soundEdge_printed_marks) (Realization edgeSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.soundEdge_printed_marks.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.ScanEdges.SoundEdgePrintedMarks.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize edgeSignature (fun _ _ word => @decide (soundEdge word) (edgeDecision word)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SoundEdgePrintedMarks

namespace CoveredScannable

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@covered_scannable) (Realization coveredMembershipSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.covered_scannable.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.ScanEdges.CoveredScannable.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coveredMembershipSignature (fun _ a word => @decide (a ∈ word) (coveredMembershipDecision a word)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CoveredScannable

end ScanEdges

namespace TimedPrefixes

namespace IndexProductionPrefix

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@index_production_prefix) (Realization indexSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.index_production_prefix.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.TimedPrefixes.IndexProductionPrefix.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize indexSignature (fun _ p c => afterMoves (indexTicks p.2 p.1) c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IndexProductionPrefix

namespace RestoreProductionPrefix

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@restore_production_prefix) (Realization restoreSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.restore_production_prefix.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.TimedPrefixes.RestoreProductionPrefix.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize restoreSignature (fun _ p c => afterMoves (evenFuel p.1 + (p.2 * 2 + 2)) c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RestoreProductionPrefix

end TimedPrefixes

end
end Reg.D5.S0.Computability.WordNetwork.BiTagPhases
