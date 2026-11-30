import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.AdditiveTripleSpectrum.WeightPushforward
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Group.ULift

/-! Observe the difference support and translated pair weights in their original statements. -/

namespace Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.WeightPushforward

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.AdditiveTripleSpectrum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open scoped BigOperators

set_option autoImplicit false
noncomputable section

section

universe u v

private abbrev SupportParams :=
  Σ G : Type u, Σ _ : AddGroup G, DecidableEq G

private abbrev supportSignature :=
  signature SupportParams (fun p => Finset p.1) (fun p => Finset p.1)

private def supportActual : Realization supportSignature :=
  realize supportSignature
    (fun _ p T => @differenceSupport p.1 p.2.1 p.2.2 T) (fun e => nomatch e)

private def supportRejected : Realization supportSignature :=
  realize supportSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem supportDependence : ObservationalDependence supportSignature.{u} supportActual := by
  refine fun _ => ⟨⟨ULift.{u} ℤ, inferInstance, inferInstance⟩, {0}, ∅, ?_⟩
  change differenceSupport ({0} : Finset (ULift.{u} ℤ)) ≠ differenceSupport ∅
  intro heq
  have hz := zero_mem_differenceSupport (T := ({0} : Finset (ULift.{u} ℤ))) (by simp)
  rw [heq] at hz
  simp [differenceSupport] at hz

private theorem singletonWeight {G : Type u} [AddGroup G] [DecidableEq G] :
    differenceWeight ({0} : Finset G) 0 = 1 := by
  simp [differenceWeight, Finset.filter_singleton]

private abbrev imageSumArena : Arena where
  signature := supportSignature
  Law R := ∀ {G : Type u} {H : Type v} [g : AddGroup G] [AddGroup H]
      [de : DecidableEq G] [DecidableEq H] (T : Finset G) (L : G →+ H),
    Set.InjOn L (↑T : Set G) → ∀ a : H,
      differenceWeight (T.image L) a =
        ∑ d ∈ (R.readout () ⟨G, g, de⟩ T).filter (fun d => L d = a), differenceWeight T d

private theorem imageSumRejected : ¬ imageSumArena.{u, v}.Law supportRejected := by
  intro h
  have he := h ({0} : Finset (ULift.{u} ℤ))
    (0 : ULift.{u} ℤ →+ ULift.{v} ℤ) (by simp [Set.InjOn]) 0
  simp [supportRejected, realize, singletonWeight] at he

def imageSumFamily :
    Registration imageSumArena (type_of% (@differenceWeight_image_eq_sum.{u, v})) where
  actual := supportActual
  bridge := Iff.rfl
  variation := ⟨@differenceWeight_image_eq_sum.{u, v}, supportRejected, imageSumRejected⟩
  sensitivity := sensitivity imageSumArena.Law supportActual supportRejected imageSumRejected
  dependence := supportDependence

private abbrev imageZeroArena : Arena where
  signature := supportSignature
  Law R := ∀ {G : Type u} {H : Type v} [g : AddGroup G] [AddGroup H]
      [de : DecidableEq G] [DecidableEq H] (T : Finset G) (L : G →+ H),
    Set.InjOn L (↑T : Set G) → ∀ {a : H},
      a ∉ (R.readout () ⟨G, g, de⟩ T).image L → differenceWeight (T.image L) a = 0

private theorem imageZeroRejected : ¬ imageZeroArena.{u, v}.Law supportRejected := by
  intro h
  have he := h ({0} : Finset (ULift.{u} ℤ))
    (0 : ULift.{u} ℤ →+ ULift.{v} ℤ) (by simp [Set.InjOn]) (a := 0)
    (by simp [supportRejected, realize])
  simp [singletonWeight] at he

def imageZeroFamily :
    Registration imageZeroArena (type_of% (@differenceWeight_image_eq_zero.{u, v})) where
  actual := supportActual
  bridge := Iff.rfl
  variation := ⟨@differenceWeight_image_eq_zero.{u, v}, supportRejected, imageZeroRejected⟩
  sensitivity := sensitivity imageZeroArena.Law supportActual supportRejected imageZeroRejected
  dependence := supportDependence

private abbrev injectivityArena : Arena where
  signature := supportSignature
  Law R := ∀ {G : Type u} {H : Type v} [g : AddGroup G] [AddGroup H]
      [de : DecidableEq G] (T : Finset G) (L : G →+ H),
    Set.InjOn L (↑T : Set G) ↔ ∀ d ∈ R.readout () ⟨G, g, de⟩ T, L d = 0 → d = 0

private theorem injectivityRejected : ¬ injectivityArena.{u, v}.Law supportRejected := by
  intro h
  have hright := (h ({0, 1} : Finset (ULift.{u} ℤ)) (0 : ULift.{u} ℤ →+ ULift.{v} ℤ)).mpr
    (by simp [supportRejected, realize])
  have he : (0 : ULift.{u} ℤ) = 1 := hright (by simp) (by simp) rfl
  exact zero_ne_one (congrArg ULift.down he)

def injectivityFamily :
    Registration injectivityArena
      (type_of% (@injOn_iff_no_nonzero_difference_sent_to_zero.{u, v})) where
  actual := supportActual
  bridge := Iff.rfl
  variation :=
    ⟨@injOn_iff_no_nonzero_difference_sent_to_zero.{u, v}, supportRejected, injectivityRejected⟩
  sensitivity := sensitivity injectivityArena.Law supportActual supportRejected injectivityRejected
  dependence := supportDependence

private abbrev zeroMemArena : Arena where
  signature := supportSignature
  Law R := ∀ {G : Type u} [g : AddGroup G] [de : DecidableEq G] {T : Finset G},
    T.Nonempty → 0 ∈ R.readout () ⟨G, g, de⟩ T

private theorem zeroMemRejected : ¬ zeroMemArena.{u}.Law supportRejected := by
  intro h
  have he := h (T := ({0} : Finset (ULift.{u} ℤ))) (by simp)
  simp [supportRejected, realize] at he

def zeroMemFamily : Registration zeroMemArena (type_of% (@zero_mem_differenceSupport.{u})) where
  actual := supportActual
  bridge := Iff.rfl
  variation := ⟨@zero_mem_differenceSupport.{u}, supportRejected, zeroMemRejected⟩
  sensitivity := sensitivity zeroMemArena.Law supportActual supportRejected zeroMemRejected
  dependence := supportDependence

private abbrev translateSignature :=
  signature (Σ G : Type u, Σ _ : AddCommGroup G, DecidableEq G)
    (fun p => Finset p.1) (fun p => p.1 → ℕ)

private def translateActual : Realization translateSignature :=
  realize translateSignature
    (fun _ p T => @differenceWeight p.1 p.2.1.toAddGroup p.2.2 T) (fun e => nomatch e)

private def translateRejected : Realization translateSignature :=
  realize translateSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private abbrev translateArena : Arena where
  signature := translateSignature
  Law R := ∀ {G : Type u} [g : AddCommGroup G] [de : DecidableEq G] (T : Finset G) (b a : G),
    differenceWeight (T.image (fun x => b + x)) a = R.readout () ⟨G, g, de⟩ T a

private theorem translateRejectedLaw : ¬ translateArena.{u}.Law translateRejected := by
  intro h
  have he := h ({0} : Finset (ULift.{u} ℤ)) 0 0
  simp [translateRejected, realize, singletonWeight] at he

private theorem translateDependence : ObservationalDependence translateSignature.{u} translateActual := by
  refine fun _ => ⟨⟨ULift.{u} ℤ, inferInstance, inferInstance⟩, {0}, ∅, ?_⟩
  intro he
  have hz := congrFun he 0
  change differenceWeight ({0} : Finset (ULift.{u} ℤ)) 0 = differenceWeight (∅ : Finset (ULift.{u} ℤ)) 0 at hz
  rw [singletonWeight] at hz
  simp [differenceWeight] at hz

def translateFamily : Registration translateArena (type_of% (@differenceWeight_translate.{u})) where
  actual := translateActual
  bridge := Iff.rfl
  variation := ⟨@differenceWeight_translate.{u}, translateRejected, translateRejectedLaw⟩
  sensitivity := sensitivity translateArena.Law translateActual translateRejected translateRejectedLaw
  dependence := translateDependence

end

def imageSumRegistration.{u, v} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@differenceWeight_image_eq_sum.{u, v}) (Realization supportSignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.AdditiveTripleSpectrum.differenceWeight_image_eq_sum.__information_unit
  realizationName := ``imageSumFamily
  realizationSource := none
  generated := false
  arena := .source ⟨imageSumArena.{u,v}⟩
  objectArena := .source ⟨imageSumArena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source imageSumArena.{u,v} ⟨imageSumFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize supportSignature.{u} (fun _ p T => @differenceSupport p.1 p.2.1 p.2.2 T) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.WeightPushforward
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def imageZeroRegistration.{u, v} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@differenceWeight_image_eq_zero.{u, v}) (Realization supportSignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.AdditiveTripleSpectrum.differenceWeight_image_eq_zero.__information_unit
  realizationName := ``imageZeroFamily
  realizationSource := none
  generated := false
  arena := .source ⟨imageZeroArena.{u,v}⟩
  objectArena := .source ⟨imageZeroArena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source imageZeroArena.{u,v} ⟨imageZeroFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize supportSignature.{u} (fun _ p T => @differenceSupport p.1 p.2.1 p.2.2 T) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.WeightPushforward
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "domain", "arg", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def injectivityRegistration.{u, v} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@injOn_iff_no_nonzero_difference_sent_to_zero.{u, v}) (Realization supportSignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.AdditiveTripleSpectrum.injOn_iff_no_nonzero_difference_sent_to_zero.__information_unit
  realizationName := ``injectivityFamily
  realizationSource := none
  generated := false
  arena := .source ⟨injectivityArena.{u,v}⟩
  objectArena := .source ⟨injectivityArena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source injectivityArena.{u,v} ⟨injectivityFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize supportSignature.{u} (fun _ p T => @differenceSupport p.1 p.2.1 p.2.2 T) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.WeightPushforward
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body",
        "domain", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def zeroMemRegistration.{u} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zero_mem_differenceSupport.{u}) (Realization supportSignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.AdditiveTripleSpectrum.zero_mem_differenceSupport.__information_unit
  realizationName := ``zeroMemFamily
  realizationSource := none
  generated := false
  arena := .source ⟨zeroMemArena.{u}⟩
  objectArena := .source ⟨zeroMemArena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source zeroMemArena.{u} ⟨zeroMemFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize supportSignature.{u} (fun _ p T => @differenceSupport p.1 p.2.1 p.2.2 T) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.WeightPushforward
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def translateRegistration.{u} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@differenceWeight_translate.{u}) (Realization translateSignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.AdditiveTripleSpectrum.differenceWeight_translate.__information_unit
  realizationName := ``translateFamily
  realizationSource := none
  generated := false
  arena := .source ⟨translateArena.{u}⟩
  objectArena := .source ⟨translateArena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source translateArena.{u} ⟨translateFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize translateSignature.{u} (fun _ p T => @differenceWeight p.1 p.2.1.toAddGroup p.2.2 T) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.WeightPushforward
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.WeightPushforward
