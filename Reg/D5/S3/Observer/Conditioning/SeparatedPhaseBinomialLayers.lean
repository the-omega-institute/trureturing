import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.SeparatedPhaseBinomialLayers
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.SeparatedPhaseBinomialLayers
open _root_.D5.S3.Observer.Conditioning.SeparatedPhaseBinomialLayers
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev layerSignature := SingleDependentReadout.signature Unit (fun _ => Observation) (fun _ => ℕ)
def measured : Realization layerSignature :=
  realize layerSignature (fun _ _ p => count p) (fun e => nomatch e)
def erased : Realization layerSignature :=
  realize layerSignature (fun _ _ _ => 128) (fun e => nomatch e)

private def fifth : Phase := ((1/5 : ℝ) : Phase)

private theorem fifth_separates : separation (⟨0,fifth⟩ : Trial) := by
  intro k hk h4 hz
  change k • ((1/5 : ℝ) : Phase)=0 at hz
  rw [←AddCircle.coe_zsmul] at hz
  have lower : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have upper : (k:ℝ) ≤ 4 := by exact_mod_cast h4
  have mem : k • (1/5:ℝ) ∈ Set.Ico 0 1 := by
    rw [zsmul_eq_mul]
    constructor <;> linarith
  have zero := (AddCircle.coe_eq_zero_iff_of_mem_Ico mem).1 hz
  rw [zsmul_eq_mul] at zero
  linarith

private theorem depends : ObservationalDependence layerSignature measured := by
  intro _
  refine ⟨(),⟨⟨0,0⟩,0,0⟩,⟨⟨fifth,0⟩,0,0⟩,?_⟩
  have nonzero : fifth ≠ 0 := by
    simpa using fifth_separates 1 le_rfl (by decide)
  change count ⟨⟨0,0⟩,0,0⟩ ≠ count ⟨⟨fifth,0⟩,0,0⟩
  simp [count,mass,binomialMass,eligible,nonzero]

abbrev layerArena : Arena where
  signature := layerSignature
  Law observer := ∀ (o : Observation), separation o.phases →
    (8 ≤ o.bits → observer.readout () () o ≤ 127*2^(o.bits-8)) ∧
    (2^o.bits < 2*count o → o.bits ≤ 7 ∧
      ∀ i j : ℕ, i ≤ o.bits → j ≤ o.bits → eligible o.phases (o.start+i)=true →
        eligible o.phases (o.start+j)=true → j ≤ i+1)

private theorem erased_fails : ¬ layerArena.Law erased := by
  intro law
  have impossible := (law ⟨⟨0,fifth⟩,8,0⟩ fifth_separates).1 (by decide)
  exact (show ¬(128 ≤ 127*2^(8-8:ℕ)) by decide) impossible

def registrationEvidence : Registration layerArena (type_of% (@phase_layer_concentration)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@phase_layer_concentration, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity layerArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@phase_layer_concentration) (Realization layerSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.SeparatedPhaseBinomialLayers.phase_layer_concentration.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.SeparatedPhaseBinomialLayers.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨layerArena⟩
  objectArena := .source ⟨layerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source layerArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize layerSignature (fun _ _ p => count p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the number of eligible vertices in the observed phase sweep.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.SeparatedPhaseBinomialLayers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","fn","arg","body","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.SeparatedPhaseBinomialLayers
