import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.PrimeForms.Crossing.CrossingNormForm
import Mathlib.Data.Set.Basic
import OmegaBuild.Commands

compile_only_with_mathlib

namespace Reg.D5.S3.PrimeForms.Crossing.CrossingNormForm

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.PrimeForms.Crossing.CrossingNormForm

noncomputable section

abbrev valueSig := Reg.Support.SingleDependentReadout.signature (Σ _ : ℤ, ℤ) (fun _ => ℤ) (fun _ => ℤ)
def values : Realization valueSig :=
  realize valueSig (fun _ tp q => Qform tp.1 tp.2 q) (fun e => nomatch e)
def zeroValues : Realization valueSig :=
  realize valueSig (fun _ _ _ => 0) (fun e => nomatch e)

private theorem valueDependence : ObservationalDependence valueSig values := by
  intro _
  exact ⟨⟨0,0⟩,0,1,by change Qform 0 0 0 ≠ Qform 0 0 1; decide⟩

abbrev shearArena : Arena where
  signature := valueSig
  Law r := ∀ t p q : ℤ, r.readout () ⟨t,p⟩ q = eisNorm (shear t p q) q
private theorem noZeroShear : ¬ shearArena.Law zeroValues := by
  intro h
  have bad := h 0 1 0
  exact (by decide : (0:ℤ) ≠ 1) bad

def shearFamily : Registration shearArena (type_of% @Qform_eq_eisNorm) where
  actual := values
  bridge := Iff.rfl
  variation := ⟨Qform_eq_eisNorm, zeroValues, noZeroShear⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ values zeroValues noZeroShear
  dependence := valueDependence

abbrev discSig := Reg.Support.SingleDependentReadout.signature ℤ (fun _ => ℤ) (fun _ => ℤ)
def squares : Realization discSig :=
  realize discSig (fun _ t c => formDiscriminant (mixedMagnitude t) c) (fun e => nomatch e)
def zeroSquares : Realization discSig :=
  realize discSig (fun _ _ _ => 0) (fun e => nomatch e)

abbrev discArena : Arena where
  signature := discSig
  Law r := ∀ t : ℤ, r.readout () t (lastCoefficient t) = eisensteinDiscriminant
private theorem noZeroDisc : ¬ discArena.Law zeroSquares := by
  intro h
  have bad := h 0
  exact (by decide : (0:ℤ) ≠ -3) bad

def discFamily : Registration discArena (type_of% @Qform_discriminant) where
  actual := squares
  bridge := Iff.rfl
  variation := ⟨Qform_discriminant, zeroSquares, noZeroDisc⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ squares zeroSquares noZeroDisc
  dependence := fun _ => ⟨0,0,1,by change formDiscriminant (mixedMagnitude 0) 0 ≠ formDiscriminant (mixedMagnitude 0) 1; decide⟩

abbrev rangeArena : Arena where
  signature := valueSig
  Law r := ∀ t n : ℤ,
    Omega.Iff (Omega.Exists (fun p : ℤ => Omega.Exists (fun q : ℤ => r.readout () ⟨t,p⟩ q = n)))
      (Omega.Exists (fun x : ℤ => Omega.Exists (fun y : ℤ => eisNorm x y = n)))

private theorem noZeroRange : ¬ rangeArena.Law zeroValues := by
  intro h
  have yes : Omega.Exists (fun x : ℤ => Omega.Exists (fun y : ℤ => eisNorm x y = 1)) :=
    ⟨1,0,by decide⟩
  obtain ⟨p,q,he⟩ := (h 0 1).mpr yes
  exact (by decide : (0:ℤ) ≠ 1) he

def rangeFamily : Registration rangeArena (type_of% @Qform_range_eq_eisNorm) where
  actual := values
  bridge := Iff.rfl
  variation := ⟨Qform_range_eq_eisNorm, zeroValues, noZeroRange⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ values zeroValues noZeroRange
  dependence := valueDependence

def shearAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Qform_eq_eisNorm) (Realization valueSig) Type Unit where
  unitName := `D5.S3.PrimeForms.Crossing.CrossingNormForm.Qform_eq_eisNorm.__information_unit
  realizationName := `Reg.D5.S3.PrimeForms.Crossing.CrossingNormForm.shearFamily
  realizationSource := none
  generated := false
  arena := .source ⟨shearArena⟩
  objectArena := .source ⟨shearArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source shearArena ⟨shearFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize valueSig values.readout values.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.PrimeForms.Crossing.CrossingNormForm
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def discAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Qform_discriminant) (Realization discSig) Type Unit where
  unitName := `D5.S3.PrimeForms.Crossing.CrossingNormForm.Qform_discriminant.__information_unit
  realizationName := `Reg.D5.S3.PrimeForms.Crossing.CrossingNormForm.discFamily
  realizationSource := none
  generated := false
  arena := .source ⟨discArena⟩
  objectArena := .source ⟨discArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source discArena ⟨discFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize discSig squares.readout squares.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.PrimeForms.Crossing.CrossingNormForm
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def rangeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Qform_range_eq_eisNorm) (Realization valueSig) Type Unit where
  unitName := `D5.S3.PrimeForms.Crossing.CrossingNormForm.Qform_range_eq_eisNorm.__information_unit
  realizationName := `Reg.D5.S3.PrimeForms.Crossing.CrossingNormForm.rangeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rangeArena⟩
  objectArena := .source ⟨rangeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rangeArena ⟨rangeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize valueSig values.readout values.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.PrimeForms.Crossing.CrossingNormForm
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

-- These mixed checks use the original native integer types and definitions.
example (t p q : ℤ) :
    p^2 - (2*t+1)*p*q + (t^2+t+1)*q^2 =
      (p-(t+1)*q)^2 + (p-(t+1)*q)*q + q^2 := by
  simp only [pow_two]
  exact Qform_eq_eisNorm t p q

example (t : ℤ) : (2*t+1)^2 - 4*(t^2+t+1) = -3 := by
  have h := Qform_discriminant t
  change (2*t+1)*(2*t+1)-4*(t*t+t+1) = (-3 : ℤ) at h
  simpa only [pow_two] using h

/-- Pointwise representability in the original coordinates and the native equality of ranges. -/
example (t : ℤ) :
    (∀ n : ℤ, (∃ p q : ℤ, Qform t p q = n) ↔ (∃ x y : ℤ, eisNorm x y = n)) ↔
    Set.range (fun z : ℤ × ℤ => z.1^2 - (2*t+1)*z.1*z.2 + (t^2+t+1)*z.2^2) =
      Set.range (fun z : ℤ × ℤ => z.1^2 + z.1*z.2 + z.2^2) := by
  have qform (p q : ℤ) : Qform t p q = p^2 - (2*t+1)*p*q + (t^2+t+1)*q^2 := by
    simp only [pow_two]
    rfl
  have norm (x y : ℤ) : eisNorm x y = x^2 + x*y + y^2 := by
    simp only [pow_two]
    rfl
  constructor
  · intro h
    ext n
    constructor
    · rintro ⟨⟨p,q⟩,hpq⟩
      obtain ⟨x,y,hn⟩ := (h n).mp ⟨p,q,(qform p q).trans hpq⟩
      exact ⟨(x,y),(norm x y).symm.trans hn⟩
    · rintro ⟨⟨x,y⟩,hn⟩
      obtain ⟨p,q,hpq⟩ := (h n).mpr ⟨x,y,(norm x y).trans hn⟩
      exact ⟨(p,q),(qform p q).symm.trans hpq⟩
  · intro h n
    constructor
    · rintro ⟨p,q,hpq⟩
      have hmem : n ∈ Set.range (fun z : ℤ × ℤ => z.1^2 - (2*t+1)*z.1*z.2 + (t^2+t+1)*z.2^2) :=
        ⟨(p,q),(qform p q).symm.trans hpq⟩
      obtain ⟨⟨x,y⟩,hxy⟩ := h ▸ hmem
      exact ⟨x,y,(norm x y).trans hxy⟩
    · rintro ⟨x,y,hxy⟩
      have hmem : n ∈ Set.range (fun z : ℤ × ℤ => z.1^2 + z.1*z.2 + z.2^2) :=
        ⟨(x,y),(norm x y).symm.trans hxy⟩
      obtain ⟨⟨p,q⟩,hpq⟩ := h.symm ▸ hmem
      exact ⟨p,q,(qform p q).trans hpq⟩

example (t n : ℤ) : (∃ p q : ℤ, Qform t p q = n) ↔ (∃ x y : ℤ, eisNorm x y = n) :=
  Qform_range_eq_eisNorm t n

end
end Reg.D5.S3.PrimeForms.Crossing.CrossingNormForm
