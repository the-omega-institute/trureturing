import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Algebra.Ring.ULift
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Ring.Equiv
import D5.S3.Analytic.Interpolation.DyadicCentralElementary

/-! The source reads the affine node `1 + 4 * u i` at the operand `u i`. Replacing this
readout by zero makes the middle coefficient vanish for degree one. -/

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Analytic.Interpolation.DyadicCentralElementary
open Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Analytic.Interpolation.DyadicCentralElementary
universe u
noncomputable section

abbrev signature : Signature where
  Params := Σ R : Type u, CommRing R
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p x => letI := p.2; 1 + 4*x) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => letI := p.2; 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {R : Type u} [ring : CommRing R] [IsDomain R] [CharZero R],
    ¬ IsUnit (2:R) → ∀ (d : ℕ) (u : Fin (2*d) → R),
      ∑ S ∈ (univ : Finset (Fin (2*d))).powersetCard d,
        (∏ i ∈ S, r.readout () ⟨R,ring⟩ (u i)) ≠ 0

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let : IsDomain (ULift.{u} ℤ) := (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).isDomain
  let : CharZero (ULift.{u} ℤ) := ⟨fun a b h => by
    have eq := congrArg ULift.down h
    exact_mod_cast (show (a : ℤ) = (b : ℤ) from eq)⟩
  have htwo : ¬ IsUnit (2 : ULift.{u} ℤ) := by
    intro hu
    have h' := hu.map ((ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toMonoidHom)
    change IsUnit (2 : ℤ) at h'
    norm_num [Int.isUnit_iff] at h'
  have hh := h (R := ULift.{u} ℤ) htwo 1 (fun _ => 0)
  apply hh
  simp [rejected, realize, powersetCard_one]

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨⟨ULift.{u} ℤ, inferInstance⟩, 0, 1, ?_⟩
  change (1 + 4*(0 : ULift.{u} ℤ)) ≠ 1 + 4*1
  intro heq
  have := congrArg ULift.down heq
  norm_num at this

def source : Registration arena.{u}
    (type_of% @central_elementary_ne_zero.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@central_elementary_ne_zero.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@central_elementary_ne_zero.{u}) (type_of% actual.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Analytic.Interpolation.DyadicCentralElementary.unit
  realizationName := `Reg.D5.S3.Analytic.Interpolation.DyadicCentralElementary.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Interpolation.DyadicCentralElementary
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end

end Reg.D5.S3.Analytic.Interpolation.DyadicCentralElementary
