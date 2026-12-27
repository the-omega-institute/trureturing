import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.RationalSpinor.CanonicalRay
import Reg.Support.UniverseSingleReadout

/-! Observations of canonical representatives and canonical ternary products. Every rejected family
has the zero quaternion as its value, which is not canonical. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.CanonicalRay
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Quantum.AURICOmega.RationalSpinor.CanonicalRay
open Omega (Quaternion)
open Omega.Ternion (IsCanonical RayEquiv canonical canonicalTriad)

private theorem nativeEq {α : Type} {a b : α} (h : Omega.Eq a b) : a = b :=
  Omega.Eq.rec rfl h

private def isZero (n : Omega.Int) : Bool :=
  Omega.Int.rec (fun n => Omega.Nat.rec true (fun _ _ => false) n) (fun _ => false) n

private abbrev zero : Quaternion :=
  ⟨Omega.Int.zero, Omega.Int.zero, Omega.Int.zero, Omega.Int.zero⟩

private theorem one_nonzero : Quaternion.one.Nonzero := fun h =>
  Bool.false_ne_true (congrArg isZero (nativeEq h.left))

private theorem zero_not_canonical {q : Quaternion} (h : IsCanonical q) (e : Omega.Eq zero q) :
    False :=
  Bool.false_ne_true (congrArg isZero
    (nativeEq (Omega.Eq.rec (motive := fun q _ => IsCanonical q → IsCanonical zero)
      (fun h => h) e h).right)).symm

private theorem one_canonical : IsCanonical Quaternion.one :=
  ⟨Omega.rfl, Omega.rfl⟩

namespace Uniqueness

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Unit)
    (fun _ => Quaternion) (fun _ => Quaternion)

def actual : Realization signature :=
  realize signature (fun _ _ x => x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {q : Quaternion} (_ : q.Nonzero),
    Omega.Exists (fun n : Quaternion =>
      Omega.And (Omega.And (IsCanonical n) (RayEquiv n q))
        (∀ m : Quaternion, IsCanonical m → RayEquiv m q → Omega.Eq (R.readout () () m) n))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Omega.Exists.elim (h one_nonzero)
    (fun n e => zero_not_canonical e.left.left (e.right n e.left.left e.left.right))

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), Quaternion.one, zero, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun q : Quaternion => isZero q.w) h)

def family : Registration arena (type_of% @canonical_representative_unique) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@canonical_representative_unique, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@canonical_representative_unique) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.CanonicalRay.Uniqueness.canonical_representative_unique
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.CanonicalRay.Uniqueness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.CanonicalRay
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Uniqueness

namespace RayEquality

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Unit)
    (fun _ => Quaternion) (fun _ => Quaternion)

def actual : Realization signature :=
  realize signature (fun _ _ x => canonical x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a b : Quaternion} (_ : a.Nonzero) (_ : b.Nonzero),
    Omega.Iff (RayEquiv a b) (Omega.Eq (canonical a) (R.readout () () b))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact zero_not_canonical (Omega.Ternion.canonical_isCanonical one_nonzero)
    ((h one_nonzero one_nonzero).mp (Omega.Ternion.RayEquiv.refl one_nonzero)).symm

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), Quaternion.one, zero, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun q : Quaternion => isZero q.w) h)

def family : Registration arena (type_of% @ray_iff_canonical_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ray_iff_canonical_eq, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ray_iff_canonical_eq) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.CanonicalRay.RayEquality.ray_iff_canonical_eq
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.CanonicalRay.RayEquality.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => canonical x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.CanonicalRay
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RayEquality

namespace Reduction

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ _ : Quaternion, Quaternion)
    (fun _ => Quaternion) (fun _ => Quaternion)

def actual : Realization signature :=
  realize signature (fun _ p x => canonicalTriad p.1 p.2 x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a b c : Quaternion} (_ : a.Nonzero) (_ : b.Nonzero) (_ : c.Nonzero),
    Omega.Eq (canonicalTriad (canonical a) (canonical b) (canonical c)) (R.readout () ⟨a, b⟩ c)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact zero_not_canonical
    (Omega.Ternion.canonicalTriad_isCanonical one_canonical one_canonical one_canonical)
    (Omega.Eq.trans (h one_nonzero one_nonzero one_nonzero).symm
      (canonical_triad_reduction one_nonzero one_nonzero one_nonzero))

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨Quaternion.one, Quaternion.one⟩, Quaternion.one, zero, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun q : Quaternion => isZero q.w) h)

def family : Registration arena (type_of% @canonical_triad_reduction) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@canonical_triad_reduction, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@canonical_triad_reduction) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.CanonicalRay.Reduction.canonical_triad_reduction
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.CanonicalRay.Reduction.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => canonicalTriad p.1 p.2 x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.CanonicalRay
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reduction

namespace TernaryLaws

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Quaternion)
    (fun _ => Quaternion) (fun _ => Quaternion)

def actual : Realization signature :=
  realize signature (fun _ p x => canonicalTriad p p x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {x y z u v : Quaternion} (_ : IsCanonical x) (_ : IsCanonical y)
    (_ : IsCanonical z) (_ : IsCanonical u) (_ : IsCanonical v),
    Omega.And (IsCanonical (canonicalTriad x y z))
      (Omega.And (Omega.Eq (R.readout () x y) y)
        (Omega.And (Omega.Eq (canonicalTriad x y y) x)
          (Omega.Eq (canonicalTriad (canonicalTriad x y z) u v)
            (canonicalTriad x y (canonicalTriad z u v)))))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact zero_not_canonical one_canonical
    (h one_canonical one_canonical one_canonical one_canonical one_canonical).right.left

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨Quaternion.one, Quaternion.one, zero, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun q : Quaternion => isZero q.w) h)

def family : Registration arena (type_of% @canonical_triad_laws) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@canonical_triad_laws, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@canonical_triad_laws) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.CanonicalRay.TernaryLaws.canonical_triad_laws
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.CanonicalRay.TernaryLaws.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => canonicalTriad p p x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.CanonicalRay
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TernaryLaws

end Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.CanonicalRay
