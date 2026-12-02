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
  Law obs := ∀ G ρ, ExposureLaw G ρ (obs.readout () G ρ)

private def fixedGap : Clock where
  weight k := if k=1 then 1 else 0
  nonneg k := by split <;> norm_num
  unitMass := by simpa using (hasSum_ite_eq (1 : ℕ) (1 : ℝ))

private theorem fixed_mean (ρ : ℝ) : retention fixedGap ρ = ρ := by
  simp [retention,fixedGap,ite_mul]

private def mean : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  (2 : ℝ)⁻¹ • (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)

private def contrast : ℝ × ℝ := (1,-1)

private theorem forces (z : ℝ) (h : ExposureLaw fixedGap 1 z) :
    hidden mean fixedGap 1 [contrast] contrast = z := by
  have norm : mean 1 = 1 := by norm_num [mean]
  have zero : mean contrast = 0 := by norm_num [mean,contrast]
  have unit : mean (contrast * contrast) = 1 := by norm_num [mean,contrast]
  have hr := (h (by norm_num) (by norm_num) _ mean norm).2.2.2
    contrast contrast contrast zero zero
  simpa [unit] using hr.1

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h₀ := forces 0 (law fixedGap 1)
  have h₁ := forces _ (hidden_gap_exposures fixedGap 1)
  rw [fixed_mean] at h₁
  linarith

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
