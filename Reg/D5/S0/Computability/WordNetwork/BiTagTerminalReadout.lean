import D5.S0.Computability.WordNetwork.BiTagTerminalReadout
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound checks for the terminal tape decoder. -/

namespace Reg.D5.S0.Computability.WordNetwork.BiTagTerminalReadout

open _root_.D5.S0.Computability.WordNetwork.BiTagTerminalReadout
open _root_.D5.S0.Computability.WordNetwork (biTagReference encodeConfig)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

set_option autoImplicit false

private abbrev AlphabetSizes := Σ _ : Nat, Nat

namespace LetterLength

private abbrev sig : Signature :=
  signature AlphabetSizes (fun _ => Nat) (fun sizes => Option (Fin sizes.1))

private def actual : Realization sig :=
  realize sig (fun _ sizes n => readLetter sizes.1 sizes.2 n) (fun e => nomatch e)

private def erased : Realization sig :=
  realize sig (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {q : Nat} (h : Nat) (letter : Letter q),
    R.readout () ⟨q, h⟩ (letterLength h letter) = some letter.value

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have bad : (none : Option (Fin 1)) = some 0 := law 2 (⟨0, false⟩ : Letter 1)
  cases bad

private theorem depends : ObservationalDependence sig actual := by
  intro r
  cases r
  refine ⟨(⟨1, 2⟩ : AlphabetSizes), 3, 0, ?_⟩
  change readLetter 1 2 3 ≠ readLetter 1 2 0
  decide +kernel

def family : Registration arena (type_of% @readLetter_length) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@readLetter_length, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := depends

noncomputable def audit :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@readLetter_length) (Realization sig) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagTerminalReadout.readLetter_length.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagTerminalReadout.LetterLength.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig
    (fun _ sizes n => readLetter sizes.1 sizes.2 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagTerminalReadout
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

end LetterLength

namespace Payload

private abbrev sig : Signature :=
  signature AlphabetSizes (fun _ => Complexity.Tape)
    (fun sizes => Option (Fin sizes.2 × List (Fin sizes.1)))

private def actual : Realization sig :=
  realize sig (fun _ sizes t => decode sizes.1 sizes.2 t) (fun e => nomatch e)

private def erased : Realization sig :=
  realize sig (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {q : Nat} (h marker : Nat) (hh : 0 < h) (_ : 0 < marker)
      (outerBlankCount : Nat) (left earlier : List Complexity.Symbol) (letters : List (Letter q)),
    R.readout () ⟨q, h⟩ (terminalTape h marker outerBlankCount left earlier letters) =
      some ((⟨h - 1, by omega⟩ : Fin h), letters.map Letter.value)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have bad : (none : Option (Fin 2 × List (Fin 1))) = some (1, [0]) :=
    @law 1 2 1 (by decide) (by decide) 0 [] [] [⟨0, false⟩]
  cases bad

private theorem depends : ObservationalDependence sig actual := by
  intro r
  cases r
  refine ⟨(⟨1, 2⟩ : AlphabetSizes),
    terminalTape 2 1 0 [] [] ([⟨0, false⟩] : List (Letter 1)),
    terminalTape 2 1 0 [] [] ([⟨0, false⟩, ⟨0, true⟩] : List (Letter 1)), ?_⟩
  change decode 1 2 (terminalTape 2 1 0 [] [] ([⟨0, false⟩] : List (Letter 1))) ≠
    decode 1 2 (terminalTape 2 1 0 [] [] ([⟨0, false⟩, ⟨0, true⟩] : List (Letter 1)))
  rw [decode_terminal 2 1 (by decide) (by decide), decode_terminal 2 1 (by decide) (by decide)]
  decide +kernel

def family : Registration arena (type_of% @decode_terminal) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@decode_terminal, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := depends

noncomputable def audit :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@decode_terminal) (Realization sig) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagTerminalReadout.decode_terminal.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagTerminalReadout.Payload.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig
    (fun _ sizes t => decode sizes.1 sizes.2 t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagTerminalReadout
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

end Payload

namespace BoundedObservation

private abbrev sig : Signature :=
  signature AlphabetSizes (fun _ => Complexity.Tape)
    (fun sizes => Option (Fin sizes.2 × List (Fin sizes.1)))

private def actual : Realization sig :=
  realize sig (fun _ sizes t => decode sizes.1 sizes.2 t) (fun e => nomatch e)

private def erased : Realization sig :=
  realize sig (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (q h fuel : Nat) (c : Complexity.Config biTagReference)
      (payload : Fin h × List (Fin q)),
    (∃ tape, Complexity.run biTagReference fuel c = some (true, tape) ∧
      R.readout () ⟨q, h⟩ tape = some payload) ↔
    ∃ tape, _root_.D5.S0.Computability.WordNetwork.run
      (_root_.D5.S0.Computability.WordNetwork.compile biTagReference (by decide)) fuel
      (encodeConfig biTagReference (by decide) c) = some (.inr (true, tape)) ∧
      decodeWords q h tape = some payload

private def positiveTape : Complexity.Tape :=
  terminalTape 2 1 0 [] [] ([⟨0, false⟩] : List (Letter 1))

private def positiveConfig : Complexity.Config biTagReference := ⟨5, positiveTape⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have step : Complexity.run biTagReference 1 positiveConfig = some (true, positiveTape) := rfl
  have read : decode 1 2 positiveTape = some ((1 : Fin 2), [0]) :=
    decode_terminal 2 1 (by decide) (by decide) 0 [] [] [⟨0, false⟩]
  have positive := (word_observation_iff 1 2 1 positiveConfig
    ((1 : Fin 2), [0])).mp ⟨positiveTape, step, read⟩
  obtain ⟨_, _, impossible⟩ := (law 1 2 1 positiveConfig (1, [0])).mpr positive
  change (none : Option (Fin 2 × List (Fin 1))) = some (1, [0]) at impossible
  cases impossible

private theorem depends : ObservationalDependence sig actual := by
  intro r
  cases r
  refine ⟨(⟨1, 2⟩ : AlphabetSizes), positiveTape, ⟨[], []⟩, ?_⟩
  change decode 1 2 positiveTape ≠ decode 1 2 ⟨[], []⟩
  have read : decode 1 2 positiveTape = some ((1 : Fin 2), [0]) :=
    decode_terminal 2 1 (by decide) (by decide) 0 [] [] [⟨0, false⟩]
  have empty : decode 1 2 ⟨[], []⟩ = none := rfl
  rw [read, empty]
  intro impossible
  cases impossible

def family : Registration arena (type_of% @word_observation_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨word_observation_iff, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := depends

noncomputable def audit :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@word_observation_iff) (Realization sig) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagTerminalReadout.word_observation_iff.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagTerminalReadout.BoundedObservation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig
    (fun _ sizes t => decode sizes.1 sizes.2 t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagTerminalReadout
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "body",
        "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BoundedObservation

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
  unitName := `D5.S0.Computability.WordNetwork.BiTagTerminalReadout.decode_ordinary_suffix.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagTerminalReadout.OrdinarySuffix.family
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
    owner := `D5.S0.Computability.WordNetwork.BiTagTerminalReadout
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
end Reg.D5.S0.Computability.WordNetwork.BiTagTerminalReadout
