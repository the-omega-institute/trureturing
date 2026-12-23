import D5.S3.Analytic.FiniteReadoutEnvelope
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Read out the squared tilt entering the sharp remainder. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.FiniteReadoutEnvelope
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Analytic.FiniteReadoutEnvelope

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ ε => ε ^ 2) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def law (R : Realization signature) : Prop :=
  ∀ A V L N g ε : ℝ, 0 ≤ L → 0 ≤ N → 0 < g → 0 ≤ ε → ε < 2 →
    let weightSquare := R.readout () () ε
    envelopeLaw A V L N g ε weightSquare

private abbrev arena : Arena := ⟨signature, law⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro bad
  have h := sharp_finite_readout_envelope 0 0 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  change envelopeLaw 0 0 1 1 1 1 (1 ^ 2) at h
  obtain ⟨d, transverse, e, q, change, he, hq, hchange, ht, hw, hs⟩ := h.2
  have hbad := bad 0 0 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  change envelopeLaw 0 0 1 1 1 1 0 at hbad
  have bound := ((hbad.1 d transverse e q change (fun z => (he z).le) hq hchange ht hw).2.2.1)
  norm_num at hs bound
  norm_num [hs] at bound

def source : Registration arena (type_of% @sharp_finite_readout_envelope) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_finite_readout_envelope, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℝ) ^ 2 ≠ 1 ^ 2
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_finite_readout_envelope) (Realization signature) Unit Unit where
  unitName := `FiniteReadoutEnvelope.sharp_finite_readout_envelope.__information_unit
  realizationName := `Reg.D5.S3.Analytic.FiniteReadoutEnvelope.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ ε => ε ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.FiniteReadoutEnvelope
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "value"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.FiniteReadoutEnvelope
