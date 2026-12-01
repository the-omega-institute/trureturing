import LeanInformationAuditInterface.Contract.Registration
import D5.S3.TotalVariation.HeightReuseCountReadout
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.TotalVariation.HeightReuseCountReadout
open _root_.D5.S3.TotalVariation.HeightReuseInverseGain
open _root_.D5.S3.TotalVariation.Pinsker
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open _root_.D5.S3.TotalVariation.HeightReuseCountReadout Polynomial

abbrev lawSig : Signature := SingleDependentReadout.signature ℕ
  (fun d => (Fin d → Bool) → ℝ) (fun d => (Fin d → Bool) → ℝ)

def lawActual : Realization lawSig := realize lawSig (fun _ _ w => w) (fun x => nomatch x)
def lawErased : Realization lawSig := realize lawSig (fun _ _ _ _ => 0) (fun x => nomatch x)

private theorem lawDependence : ObservationalDependence lawSig lawActual := by
  intro _
  refine ⟨0,fun _ => 0,fun _ => 1,?_⟩
  intro h
  have := congrFun h (fun _ => false)
  norm_num [lawActual,realize] at this

abbrev lawArena : Arena where
  signature := lawSig
  Law R := ∀ {d : ℕ} (w : (Fin d → Bool) → ℝ),
    (∑ k : Fin (d+1), C (observedCounts (R.readout () d w) k) * countColumn d k) =
      ∑ r : Fin d → Bool, C (w r) * X^(countBits r).val

private theorem lawFailed : ¬ lawArena.Law lawErased := by
  intro h
  have test := @h 0 (fun _ => 1)
  simp [lawErased,realize,observedCounts,countBits] at test
def evidenceLaw : Registration lawArena (type_of% (@count_law_reconstruction)) where
  actual := lawActual
  bridge := Iff.rfl
  variation := ⟨@count_law_reconstruction,lawErased,lawFailed⟩
  sensitivity := SingleDependentReadout.sensitivity lawArena.Law lawActual lawErased lawFailed
  dependence := lawDependence

def registrationLaw : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@count_law_reconstruction) (Realization lawSig) Unit Unit where
  unitName := `D5.S3.TotalVariation.HeightReuseCountReadout.count_law_reconstruction.audit
  realizationName := `Reg.D5.S3.TotalVariation.HeightReuseCountReadout.evidenceLaw
  realizationSource := none
  generated := false
  arena := .source ⟨lawArena⟩
  objectArena := .source ⟨lawArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lawArena ⟨evidenceLaw⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lawSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.TotalVariation.HeightReuseCountReadout
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","fn","arg","arg","body","fn","arg","arg","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


abbrev tensorSig : Signature :=
  SingleDependentReadout.signature ℕ (fun n => Fin (n+2) → ℝ)
    (fun n => Fin (n+2) → ℝ)

def tensorActual : Realization tensorSig := realize tensorSig (fun _ _ e => e) (fun x => nomatch x)
def tensorVanishedRead : Realization tensorSig := realize tensorSig (fun _ _ _ _ => 0) (fun x => nomatch x)

private theorem tensorDependence : ObservationalDependence tensorSig tensorActual := by
  intro _
  refine ⟨0,fun _ => 0,fun _ => 2,?_⟩
  intro h
  have := congrFun h 0
  norm_num [tensorActual,realize] at this

abbrev tensorArena : Arena where
  signature := tensorSig
  Law R := ∀ (n : ℕ) (C : ℝ) (_ : 0 ≤ C),
    (∀ e : Fin (n+2) → ℝ, (∑ i, e i) = 0 →
      totalVariation (decode (countDecoder (n+1)) e) 0 ≤
        C * errorSize (R.readout () n e)) ↔ 4*5^n ≤ C

private theorem tensorVanished : ¬ tensorArena.Law tensorVanishedRead := by
  intro h
  have test := (h 0 4 (by norm_num)).mpr (by norm_num)
  have bogus : ∀ e : Fin 2 → ℝ, (∑ i,e i)=0 →
        totalVariation (decode (countDecoder 1) e) 0 ≤ 0 * errorSize e := by
    intro e he
    simpa [tensorVanishedRead,realize,errorSize,totalVariation] using test e he
  have no := (count_inverse_gain 0 0 le_rfl).mp bogus
  norm_num at no

def evidenceGain : Registration tensorArena (type_of% (@count_inverse_gain)) where
  actual := tensorActual
  bridge := Iff.rfl
  variation := ⟨@count_inverse_gain,tensorVanishedRead,tensorVanished⟩
  sensitivity := SingleDependentReadout.sensitivity tensorArena.Law tensorActual tensorVanishedRead tensorVanished
  dependence := tensorDependence

def registrationGain : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@count_inverse_gain) (Realization tensorSig) Unit Unit where
  unitName := `D5.S3.TotalVariation.HeightReuseCountReadout.count_inverse_gain.audit
  realizationName := `Reg.D5.S3.TotalVariation.HeightReuseCountReadout.evidenceGain
  realizationSource := none
  generated := false
  arena := .source ⟨tensorArena⟩
  objectArena := .source ⟨tensorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source tensorArena ⟨evidenceGain⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tensorSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.TotalVariation.HeightReuseCountReadout
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","fn","arg","body","body","arg","arg","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Reg.D5.S3.TotalVariation.HeightReuseCountReadout
