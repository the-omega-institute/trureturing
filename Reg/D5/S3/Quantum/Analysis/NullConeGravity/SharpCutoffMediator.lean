import D5.S3.Quantum.Analysis.NullConeGravity.SharpCutoffMediator
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Registration for dependence of the omitted overlap on its mass coefficient. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.SharpCutoffMediator
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.SharpCutoffMediator

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℂ)
    (fun _ => ℕ → ℕ → ℕ → ℂ → ℂ → ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ mass => omittedPairing mass) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let readout : ℂ → ℕ → ℕ → ℕ → ℂ → ℂ → ℂ := R.readout () ()
    ∀ (mass : ℂ) (R i j : ℕ) (gradient kinetic : ℂ),
      0 < i → i < j → j ≤ R →
      readout mass R i j gradient kinetic =
        (mass + gradient * (R : ℂ) * ((R + i : ℕ) : ℂ)) * kinetic / 16

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hbad := h 16 4 1 2 0 1 (by decide) (by decide) (by decide)
  change (0 : ℂ) = (16 + 0 * ((4 : ℕ) : ℂ) * ((4 + 1 : ℕ) : ℂ)) * 1 / 16 at hbad
  norm_num at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 16, ?_⟩
  intro heq
  have hscalar : omittedPairing 0 4 1 2 0 1 = omittedPairing 16 4 1 2 0 1 :=
    congrFun (congrFun (congrFun (congrFun (congrFun heq 4) 1) 2) 0) 1
  rw [sharp_cutoff_mediator 0 4 1 2 0 1 (by decide) (by decide) (by decide),
    sharp_cutoff_mediator 16 4 1 2 0 1 (by decide) (by decide) (by decide)] at hscalar
  norm_num at hscalar

def source : Registration arena (type_of% @sharp_cutoff_mediator) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_cutoff_mediator, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_cutoff_mediator) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``sharp_cutoff_mediator "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ A => omittedPairing A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.SharpCutoffMediator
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

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.SharpCutoffMediator
