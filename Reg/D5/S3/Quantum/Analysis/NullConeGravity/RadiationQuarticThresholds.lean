import D5.S3.Quantum.Analysis.NullConeGravity.RadiationQuarticThresholds
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Registration for the saturated Descartes checker and its positive-root multiset. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.RadiationQuarticThresholds
open LeanInformationAudit Polynomial

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.RadiationQuarticThresholds

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ[X]) (fun _ => Multiset ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => PositiveRoots p) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let roots : ℝ[X] → Multiset ℝ := R.readout () ()
    ∀ (p : ℝ[X]) (n : ℕ) (c : Certificate p n), Isolates (roots p) c

private theorem checked_card {n : ℕ} {p : ℝ[X]} {c : Certificate p n} {roots : Multiset ℝ}
    (checked : Isolates roots c) : roots.card = n := by
  obtain ⟨x, -, hx⟩ := checked
  rw [hx]
  change (Finset.univ.map x).card = n
  simp

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have zero_card := checked_card (law transition 3 radiationQuarticCertificate)
  change Multiset.card (0 : Multiset ℝ) = 3 at zero_card
  simp at zero_card

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), transition, 1, ?_⟩
  change PositiveRoots transition ≠ PositiveRoots 1
  intro heq
  have h3 := checked_card (isolation_sound transition 3 radiationQuarticCertificate)
  rw [heq] at h3
  simp [PositiveRoots] at h3

def source : Registration arena (type_of% @isolation_sound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isolation_sound, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isolation_sound) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.NullConeGravity.RadiationQuarticThresholds.isolation_sound.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.RadiationQuarticThresholds.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => PositiveRoots p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.RadiationQuarticThresholds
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

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.RadiationQuarticThresholds
