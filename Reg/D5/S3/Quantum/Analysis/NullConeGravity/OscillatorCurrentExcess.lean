import D5.S3.Quantum.Analysis.NullConeGravity.OscillatorCurrentExcess
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

/-! Source-equivalent oscillator pairing registration. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.OscillatorCurrentExcess

open _root_.D5.S3.Quantum.Analysis.NullConeGravity.OscillatorCurrentExcess
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Quadratures) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ d => pairingNormSq d) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let observe := R.readout () ()
    ∀ d : Quadratures,
      let w := d.frequency
      let j := current d
      let G := energy d
      let a := d.positionRe
      let b := d.positionIm
      let x := d.velocityRe
      let y := d.velocityIm
      G - w * j = (x - w * b) ^ 2 + (y + w * a) ^ 2 ∧
      G + w * j = (x + w * b) ^ 2 + (y - w * a) ^ 2 ∧
      observe d = (G - w * j) * (G + w * j) ∧
      observe d = G ^ 2 - w ^ 2 * j ^ 2 ∧
      (0 < w → 0 < j →
        w * j ≤ G ∧
        (G = w * j ↔ x = w * b ∧ y = -(w * a)) ∧
        (observe d = 0 ↔ G = w * j) ∧
        (G = w * j → 2 * w * (a ^ 2 + b ^ 2) = j))

private noncomputable abbrev balanced : Quadratures := ⟨2, 1 / 2, 0, 0, -1⟩

private noncomputable abbrev varied : Quadratures := ⟨2, 1 / 2, 0, 1, -1⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hh := (h varied).2.2.1
  change (0 : ℝ) = (energy varied - varied.frequency * current varied) *
    (energy varied + varied.frequency * current varied) at hh
  norm_num [varied, energy, current] at hh

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), balanced, varied, ?_⟩
  change pairingNormSq balanced ≠ pairingNormSq varied
  norm_num [balanced, varied, pairingNormSq]

def source : Registration arena (type_of% @oscillator_current_excess) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨oscillator_current_excess, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@oscillator_current_excess) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.NullConeGravity.OscillatorCurrentExcess.oscillator_current_excess.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.OscillatorCurrentExcess.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => pairingNormSq d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.OscillatorCurrentExcess
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.OscillatorCurrentExcess
