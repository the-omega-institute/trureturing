import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse
open _root_.D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev harmonicSignature := SingleDependentReadout.signature ℝ (fun _ => Signal) (fun _ => ℕ → ℝ)

def measured : Realization harmonicSignature :=
  realize harmonicSignature (fun _ a s => harmonic a s) (fun e => nomatch e)

def erased : Realization harmonicSignature :=
  realize harmonicSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def first : Signal := ⟨1,1,0⟩
private def second : Signal := ⟨-1,1,0⟩

private theorem depends : ObservationalDependence harmonicSignature measured := by
  intro _
  refine ⟨0,first,second,?_⟩
  intro same
  have h := congrFun same 1
  change harmonic 0 first 1 = harmonic 0 second 1 at h
  norm_num [harmonic,first,second] at h

abbrev harmonicArena : Arena where
  signature := harmonicSignature
  Law observer := ∀ offset, harmonicLaw offset (observer.readout () offset)

private theorem erased_fails : ¬harmonicArena.Law erased := by
  intro law
  have eq := ((law 0).2.2.1 first second (by norm_num [first]) (by norm_num [first])
    (by norm_num [second]) (by norm_num [second])).mp (fun _ _ _ => rfl)
  norm_num [coordinates,first,second] at eq

def registrationEvidence : Registration harmonicArena (type_of% (@folded_prime_harmonic_inverse)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@folded_prime_harmonic_inverse, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity harmonicArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@folded_prime_harmonic_inverse) (Realization harmonicSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse.folded_prime_harmonic_inverse.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨harmonicArena⟩
  objectArena := .source ⟨harmonicArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source harmonicArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize harmonicSignature (fun _ a s => harmonic a s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The observed harmonic sequence changes with the signal at the calibrated angular offset.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace SecondOrder

abbrev signature := SingleDependentReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

def measured : Realization signature :=
  realize signature (fun _ p R => m p.1 p.2 R 2) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (B x R : ℝ), r.readout () ⟨B, x⟩ R = B * (2 * x ^ 2 - R)

private theorem depends : ObservationalDependence signature measured := by
  intro _
  refine ⟨⟨1, 1⟩, 0, 1, ?_⟩
  change m 1 1 0 2 ≠ m 1 1 1 2
  norm_num [m_two]

private theorem erased_fails : ¬arena.Law erased := by
  intro law
  have h := law 1 1 1
  change (0 : ℝ) = 1 * (2 * 1 ^ 2 - 1) at h
  norm_num at h

def source : Registration arena (type_of% (@m_two)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@m_two, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@m_two) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse.m_two.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse.SecondOrder.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p R => m p.1 p.2 R 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source selector measures the gain-weighted second recurrence value.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","fn","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SecondOrder

namespace HarmonicOrder

abbrev signature := SingleDependentReadout.signature (Σ _ : ℝ, Σ _ : ℝ, ℝ) (fun _ => ℕ) (fun _ => ℝ)

def measured : Realization signature :=
  realize signature (fun _ p x => m p.1 (p.2.1 * Real.cos p.2.2) (p.2.1 ^ 2) x) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (B r₀ θ : ℝ) (n : ℕ), r.readout () ⟨B, r₀, θ⟩ n = B * r₀ ^ n * Real.cos ((n : ℝ) * θ)

private theorem depends : ObservationalDependence signature measured := by
  intro _
  refine ⟨⟨1, 2, 0⟩, 0, 1, ?_⟩
  change m 1 (2 * Real.cos 0) (2 ^ 2) 0 ≠ m 1 (2 * Real.cos 0) (2 ^ 2) 1
  norm_num [m, u]

private theorem erased_fails : ¬arena.Law erased := by
  intro law
  have h := law 1 2 0 1
  change (0 : ℝ) = (1 : ℝ) * (2 : ℝ) ^ (1 : ℕ) * Real.cos ((↑(1 : ℕ) : ℝ) * 0) at h
  norm_num at h

def source : Registration arena (type_of% (@m_eq_harmonic)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@m_eq_harmonic, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@m_eq_harmonic) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse.m_eq_harmonic.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse.HarmonicOrder.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => m p.1 (p.2.1 * Real.cos p.2.2) (p.2.1 ^ 2) x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source selector measures the recurrence evaluated at the observed harmonic order.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse
    definition := none
    coordinates := #[0,1,2]
    readouts := #[{
      path := #["body","body","body","body","fn","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HarmonicOrder

end Reg.D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse
