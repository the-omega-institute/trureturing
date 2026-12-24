import D5.S3.Quantum.AURICOmega.SheetBeat.GuardedChronologicalRows
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Typed registrations for the chronological row laws at an identity cut. -/

namespace Reg.D5.S3.Quantum.AURICOmega.SheetBeat.GuardedChronologicalRows

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw (productPerm)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.RationalLabTransfer
  (Mat chronologicalProduct chronologicalRows chronologicalRows_length)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.GuardedChronologicalRows

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private abbrev appendSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => List (Fin 64)) (fun _ => List (Fin 3))

private def appendActual : Realization appendSignature :=
  realize appendSignature (fun _ _ p => chronologicalRows p) (fun e => nomatch e)

private def constantPrefixRows : Realization appendSignature :=
  realize appendSignature (fun _ _ _ => [0]) (fun e => nomatch e)

private abbrev appendArena : Arena where
  signature := appendSignature
  Law R := ∀ (p s : List (Fin 64)) (_hp : productPerm p = Equiv.refl (Fin 3)),
    chronologicalRows (p ++ s) = R.readout () () p ++ chronologicalRows s

private theorem constantPrefixRowsFails : ¬ appendArena.Law constantPrefixRows := by
  intro h
  have hnil := h [] [] rfl
  change ([] : List (Fin 3)) = [0] at hnil
  contradiction

private theorem appendDepends : ObservationalDependence appendSignature appendActual := by
  intro _
  refine ⟨(), [], [0], ?_⟩
  change chronologicalRows [] ≠ chronologicalRows [0]
  intro h
  have hlen := congrArg List.length h
  simp only [chronologicalRows_length, List.length_nil, List.length_cons] at hlen
  contradiction

/-- The prefix row trace that appears on the right of the chronological append law. -/
def appendSource : Registration appendArena (type_of% @chronologicalRows_append_of_identity) where
  actual := realize appendSignature (fun _ _ p => chronologicalRows p) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@chronologicalRows_append_of_identity, constantPrefixRows, constantPrefixRowsFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity appendArena.Law appendActual
    constantPrefixRows constantPrefixRowsFails
  dependence := appendDepends

def appendRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@chronologicalRows_append_of_identity) (Realization appendSignature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Quantum.AURICOmega.SheetBeat.GuardedChronologicalRows
      "chronologicalRows_append_of_identity") "__information_unit"
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.GuardedChronologicalRows.appendSource
  realizationSource := none
  generated := false
  arena := .source ⟨appendArena⟩
  objectArena := .source ⟨appendArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source appendArena ⟨appendSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize appendSignature (fun _ _ p => chronologicalRows p)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.GuardedChronologicalRows
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev guardSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Nat) (fun _ => List (Fin 3))

private def guardActual : Realization guardSignature :=
  realize guardSignature (fun _ _ g => guardRows g) (fun e => nomatch e)

private def emptyGuardRows : Realization guardSignature :=
  realize guardSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev guardArena : Arena where
  signature := guardSignature
  Law R := ∀ (p : List (Fin 64)) (g : Nat)
    (_hMatrix : chronologicalProduct p = (1 : Mat))
    (_hFrame : productPerm p = Equiv.refl (Fin 3)),
    chronologicalProduct (p ++ guardWord g) = (1 : Mat) ∧
      productPerm (p ++ guardWord g) = Equiv.refl (Fin 3) ∧
      (guardWord g).length = 136 * g + 6 ∧
      chronologicalRows (p ++ guardWord g) = chronologicalRows p ++ R.readout () () g

private theorem emptyGuardRowsFails : ¬ guardArena.Law emptyGuardRows := by
  intro h
  have hrows := (h [] 0 rfl rfl).2.2.2
  change chronologicalRows (guardWord 0) = [] at hrows
  have hlen : (guardWord 0).length = 0 := by
    simpa only [chronologicalRows_length, List.length_nil] using congrArg List.length hrows
  exact (by decide +kernel : (guardWord 0).length ≠ 0) hlen

private theorem guardDepends : ObservationalDependence guardSignature guardActual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change guardRows 0 ≠ guardRows 1
  intro h
  exact (by decide +kernel : (guardRows 0).length ≠ (guardRows 1).length)
    (congrArg List.length h)

/-- The guard row suffix as a function of the repetition count. -/
def guardSource : Registration guardArena (type_of% @guard_history) where
  actual := realize guardSignature (fun _ _ g => guardRows g) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@guard_history, emptyGuardRows, emptyGuardRowsFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity guardArena.Law guardActual
    emptyGuardRows emptyGuardRowsFails
  dependence := guardDepends

def guardRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@guard_history) (Realization guardSignature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Quantum.AURICOmega.SheetBeat.GuardedChronologicalRows "guard_history")
    "__information_unit"
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.GuardedChronologicalRows.guardSource
  realizationSource := none
  generated := false
  arena := .source ⟨guardArena⟩
  objectArena := .source ⟨guardArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source guardArena ⟨guardSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize guardSignature (fun _ _ g => guardRows g) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.GuardedChronologicalRows
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.SheetBeat.GuardedChronologicalRows
