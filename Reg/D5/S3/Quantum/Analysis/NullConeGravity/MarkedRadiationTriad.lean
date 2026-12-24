import D5.S3.Quantum.Analysis.NullConeGravity.MarkedRadiationTriad
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Registration for the ordered marked radiation coefficient. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.MarkedRadiationTriad
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.MarkedRadiationTriad

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℂ)
    (fun _ => ℂ → ℂ → ℂ → ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ H => orderedTriad H) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let readout : ℂ → ℂ → ℂ → ℂ → ℂ := R.readout () ()
    ∀ H multiplier p q : ℂ, readout H multiplier p q = orderedSymbol H multiplier p q

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := congrArg Complex.re (law 1 1 1 1)
  change (0 : ℂ).re = (orderedSymbol 1 1 1 1).re at h
  norm_num [orderedSymbol, Complex.add_re, Complex.sub_re, Complex.neg_re,
    Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, pow_succ] at h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1, 0, ?_⟩
  intro hs
  have h := congrArg (fun f : ℂ → ℂ → ℂ → ℂ => (f 1 1 1).re) hs
  change (orderedTriad 1 1 1 1).re = (orderedTriad 0 1 1 1).re at h
  have law := marked_radiation_triad
  dsimp only at law
  rw [law, law] at h
  norm_num [orderedSymbol, Complex.add_re, Complex.sub_re, Complex.neg_re,
    Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, pow_succ] at h

def source : Registration arena (type_of% @marked_radiation_triad) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@marked_radiation_triad, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@marked_radiation_triad) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.NullConeGravity.MarkedRadiationTriad.marked_radiation_triad.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.MarkedRadiationTriad.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ H => orderedTriad H) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.MarkedRadiationTriad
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

end

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.MarkedRadiationTriad
