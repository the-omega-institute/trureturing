import D5.S3.Geometry.Lorentz.ThreeEmitterExchange
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Source registration for the squared modal-linewidth deficit. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Geometry.Lorentz.ThreeEmitterExchange
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.ThreeEmitterExchange

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ w => w.im) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def modalLaw (R : Realization signature) : Prop :=
  ∀ (x j a b : ℝ) (w : ℂ),
    w ^ 2 = ((x : ℂ) - (b : ℂ) / 2 * Complex.I) ^ 2 +
      8 * ((j : ℂ) - (a : ℂ) / 2 * Complex.I) ^ 2 →
    let p := x ^ 2 + 8 * j ^ 2
    let q := b ^ 2 / 4 + 2 * a ^ 2
    (q - (R.readout () () w) ^ 2) * (p + w.im ^ 2) = 2 * (a * x - b * j) ^ 2 ∧
    |w.im| ≤ Real.sqrt q ∧
    (|w.im| = Real.sqrt q ↔ a * x = b * j) ∧
    w.im ^ 2 =
      (Real.sqrt ((p - q) ^ 2 + 4 * (x * b / 2 + 4 * j * a) ^ 2) - (p - q)) / 2 ∧
    (0 < q → Real.sqrt q - |w.im| =
      (q - w.im ^ 2) / (Real.sqrt q + |w.im|))

private abbrev arena : Arena := ⟨signature, modalLaw⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have hw : Complex.I ^ 2 =
      ((0 : ℂ) - (2 : ℂ) / 2 * Complex.I) ^ 2 +
        8 * ((0 : ℂ) - (0 : ℂ) / 2 * Complex.I) ^ 2 := by
    norm_num [Complex.I_sq]
  have bad := (law 0 0 0 2 Complex.I hw).1
  change ((2 : ℝ) ^ 2 / 4 + 2 * 0 ^ 2 - 0 ^ 2) *
    (0 ^ 2 + 8 * 0 ^ 2 + Complex.I.im ^ 2) = 2 * (0 * 0 - 2 * 0) ^ 2 at bad
  norm_num at bad

def source : Registration arena (type_of% modal_linewidth) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨modal_linewidth, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, Complex.I, ?_⟩
    change (0 : ℂ).im ≠ Complex.I.im
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    modal_linewidth (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.ThreeEmitterExchange.modal_linewidth.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.ThreeEmitterExchange.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ w => w.im) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.ThreeEmitterExchange
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.ThreeEmitterExchange
