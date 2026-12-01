import LeanInformationAuditInterface.Contract.Registration
import D5.S3.TotalVariation.HeterogeneousHeightReuseNoise
import Reg.Support.SingleDependentReadout
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic

noncomputable section
namespace Reg.D5.S3.TotalVariation.HeterogeneousHeightReuseNoise
open _root_.D5.S3.TotalVariation.HeterogeneousHeightReuseNoise
open _root_.D5.S3.TotalVariation.HeightReuseInverseGain
open _root_.D5.S3.TotalVariation.Pinsker
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
universe u

abbrev bitSig := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)
def bitActual : Realization bitSig := realize bitSig (fun _ _ η => η) (fun v => nomatch v)
def bitErased : Realization bitSig := realize bitSig (fun _ _ _ => 0) (fun v => nomatch v)
private theorem bitDependence : ObservationalDependence bitSig bitActual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  norm_num [bitActual,realize]

abbrev bitArena : Arena where
  signature := bitSig
  Law R := ∀ (η : ℝ) (_ : η < 1/2) (r s : Bool),
    (∑ o : Bool, inverseGate (R.readout () () η) r o * forwardGate η o s) = if r=s then 1 else 0

private theorem bitFailed : ¬ bitArena.Law bitErased := by
  intro h
  have wrong := h (1/4) (by norm_num) false true
  norm_num [bitErased,realize,inverseGate,forwardGate,amplitude] at wrong
def evidenceGate : Registration bitArena (type_of% (@inverse_gate_cancels_flips)) where
  actual := bitActual
  bridge := Iff.rfl
  variation := ⟨@inverse_gate_cancels_flips,bitErased,bitFailed⟩
  sensitivity := SingleDependentReadout.sensitivity bitArena.Law bitActual bitErased bitFailed
  dependence := bitDependence

def registrationGate : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@inverse_gate_cancels_flips) (Realization bitSig) Unit Unit where
  unitName := `D5.S3.TotalVariation.HeterogeneousHeightReuseNoise.inverse_gate_cancels_flips.audit
  realizationName := `Reg.D5.S3.TotalVariation.HeterogeneousHeightReuseNoise.evidenceGate
  realizationSource := none
  generated := false
  arena := .source ⟨bitArena⟩
  objectArena := .source ⟨bitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source bitArena ⟨evidenceGate⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize bitSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.TotalVariation.HeterogeneousHeightReuseNoise
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","fn","arg","arg","body","fn","arg","fn","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]



abbrev gainSig := UniverseSingleReadout.signature (Type u) (fun I => (I → Bool) → ℝ)
  (fun I => (I → Bool) → ℝ)
def gainActual : Realization gainSig.{u} := realize gainSig (fun _ _ e => e) (fun v => nomatch v)
def gainErased : Realization gainSig.{u} := realize gainSig (fun _ _ _ _ => 0) (fun v => nomatch v)
private theorem gainDependence : ObservationalDependence gainSig.{u} gainActual := by
  intro _
  refine ⟨ULift.{u} Unit, fun _ => 0, fun _ => 1, ?_⟩
  intro h
  have := congrFun h (fun _ => false)
  norm_num [gainActual,realize] at this

abbrev gainArena : Arena where
  signature := gainSig.{u}
  Law R := ∀ {I : Type u} [Fintype I] [DecidableEq I] (η : I → ℝ)
    (_ : ∀ i, 0 ≤ η i) (_ : ∀ i, η i < 1/2)
    (j : I) (_ : ∀ i, η i ≤ η j) (C : ℝ) (_ : 0 ≤ C),
    (∀ e : (I → Bool) → ℝ, (∑ o, e o)=0 →
      totalVariation (decode (jointInverse η) e) 0 ≤ C*errorSize (R.readout () I e)) ↔
      (∏ i, columnMass (η i)) - (∏ i ∈ Finset.univ.erase j, columnMass (η i)) ≤ C

private theorem gainFailed : ¬ gainArena.{u}.Law gainErased := by
  intro h
  let I := ULift.{u} Unit
  let η (_ : I) : ℝ := 1/4
  let j : I := ⟨()⟩
  have h₀ (i : I) : 0 ≤ η i := by norm_num [η]
  have h₁ (i : I) : η i < 1/2 := by norm_num [η]
  have hm (i : I) : η i ≤ η j := le_rfl
  have correct : (∏ i : I, columnMass (η i)) - (∏ i ∈ Finset.univ.erase j, columnMass (η i)) = 8 := by
    norm_num [I,η,j,columnMass,amplitude]
  have z := (@h I inferInstance inferInstance η h₀ h₁ j hm 8 (by norm_num)).mpr correct.le
  have out : ∀ e : (I → Bool) → ℝ, (∑ o,e o)=0 →
    totalVariation (decode (jointInverse η) e) 0 ≤ 0*errorSize e := by
    intro e he
    simpa [gainErased,realize,errorSize,totalVariation] using z e he
  have no := (heterogeneous_reporting_gain η h₀ h₁ j hm 0 le_rfl).mp out
  linarith
def evidenceGain : Registration gainArena.{u} (type_of% (@heterogeneous_reporting_gain.{u})) where
  actual := gainActual
  bridge := Iff.rfl
  variation := ⟨@heterogeneous_reporting_gain.{u},gainErased,gainFailed⟩
  sensitivity := UniverseSingleReadout.sensitivity gainArena.{u}.Law gainActual gainErased gainFailed
  dependence := gainDependence

def registrationGain : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@heterogeneous_reporting_gain.{u}) (Realization gainSig.{u}) Unit Unit where
  unitName := `D5.S3.TotalVariation.HeterogeneousHeightReuseNoise.heterogeneous_reporting_gain.audit
  realizationName := `Reg.D5.S3.TotalVariation.HeterogeneousHeightReuseNoise.evidenceGain
  realizationSource := none
  generated := false
  arena := .source ⟨gainArena.{u}⟩
  objectArena := .source ⟨gainArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gainArena.{u} ⟨evidenceGain⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gainSig.{u} (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.TotalVariation.HeterogeneousHeightReuseNoise
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","fn","arg","body","body","arg","arg","arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]



end Reg.D5.S3.TotalVariation.HeterogeneousHeightReuseNoise
