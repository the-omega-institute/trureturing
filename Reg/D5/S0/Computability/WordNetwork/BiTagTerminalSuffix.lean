import D5.S0.Computability.WordNetwork.BiTagTerminalSuffix
import Reg.D5.S0.Computability.WordNetwork.BiTagTerminalReadout
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Batteries.Tactic.OpenPrivate

/-! Bind the existing decoder to the forward ordinary-letter suffix. -/

namespace Reg.D5.S0.Computability.WordNetwork.BiTagTerminalSuffix

open _root_.D5.S0.Computability.WordNetwork.BiTagTerminalReadout (decode)
open _root_.D5.S0.Computability.WordNetwork.BiTagTerminalSuffix (decode_ordinary_suffix)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open private Payload.sig Payload.actual Payload.erased Payload.depends from
  Reg.D5.S0.Computability.WordNetwork.BiTagTerminalReadout

set_option autoImplicit false

namespace OrdinarySuffix

open _root_.D5.S0.Computability.WordNetwork.BiTagInput (b sep aData)

private abbrev arena : Arena where
  signature := Payload.sig
  Law R := ∀ {q : Nat} (h marker : Nat) (hh : 0 < h) (_ : 0 < marker)
      (padding : Nat) (left earlier : List Complexity.Symbol) (letters : List (Fin q)),
    R.readout () ⟨q, h⟩
      ⟨left, (.blank :: (earlier ++ [sep, sep] ++ List.replicate marker b ++ [sep] ++
        letters.flatMap aData ++ [b, b, b])) ++ List.replicate padding .blank⟩ =
      some ((⟨h - 1, by omega⟩ : Fin h), letters)

private theorem erased_fails : ¬ arena.Law Payload.erased := by
  intro law
  have bad : (none : Option (Fin 2 × List (Fin 1))) = some (1, [0]) :=
    @law 1 2 1 (by decide) (by decide) 0 [] [] [0]
  cases bad

def family : Registration arena (type_of% @decode_ordinary_suffix) where
  actual := Payload.actual
  bridge := Iff.rfl
  variation := ⟨@decode_ordinary_suffix, Payload.erased, erased_fails⟩
  sensitivity := sensitivity arena.Law Payload.actual Payload.erased erased_fails
  dependence := Payload.depends

noncomputable def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@decode_ordinary_suffix) (Realization Payload.sig) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagTerminalSuffix.decode_ordinary_suffix.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagTerminalSuffix.OrdinarySuffix.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Payload.sig
    (fun _ sizes t => decode sizes.1 sizes.2 t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagTerminalSuffix
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrdinarySuffix

end Reg.D5.S0.Computability.WordNetwork.BiTagTerminalSuffix
