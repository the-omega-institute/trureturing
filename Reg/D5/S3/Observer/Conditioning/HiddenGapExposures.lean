import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.HiddenGapExposures
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

/-! # Observational dependence of the mean retention -/

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.HiddenGapExposures
open _root_.D5.S3.Observer.Conditioning.HiddenGapExposures
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev signature := SingleDependentReadout.signature Clock (fun _ => ℝ) (fun _ => ℝ)

def measured : Realization signature :=
  realize signature (fun _ G ρ => retention G ρ) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law obs := ∀ G ρ, EffectiveLaw G ρ (obs.readout () G ρ)

private def fixedGap : Clock where
  weight k := if k=1 then 1 else 0
  nonneg k := by split <;> norm_num
  unitMass := by simpa using (hasSum_ite_eq (1 : ℕ) (1 : ℝ))

private theorem fixed_mean (ρ : ℝ) : retention fixedGap ρ = ρ := by
  simp [retention,fixedGap,ite_mul]

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have valid := ((hidden_gap_exposures fixedGap 1) _).2 (fun _ _ => rfl)
  have bad := ((law fixedGap 1) _).1 valid (by norm_num) (by norm_num)
  change retention fixedGap 1 = 0 at bad
  rw [fixed_mean] at bad
  norm_num at bad

private theorem depends : ObservationalDependence signature measured := by
  intro _
  refine ⟨fixedGap,0,1,?_⟩
  change retention fixedGap 0 ≠ retention fixedGap 1
  rw [fixed_mean,fixed_mean]
  norm_num

def evidence : Registration arena (type_of% (@hidden_gap_exposures)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@hidden_gap_exposures,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hidden_gap_exposures) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.HiddenGapExposures.hidden_gap_exposures.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.HiddenGapExposures.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ G ρ => retention G ρ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The producer derives the origin from the mean retention.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.HiddenGapExposures
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.HiddenGapExposures
