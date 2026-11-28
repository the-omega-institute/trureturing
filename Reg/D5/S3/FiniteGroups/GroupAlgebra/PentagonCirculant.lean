import LeanInformationAuditInterface.Contract.Registration
import D5.S3.FiniteGroups.GroupAlgebra.PentagonCirculant
import Reg.Support.DependentFamily
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Algebra.Ring.ULift
import Mathlib.Order.Lattice

/-! Source registration for the square in the five-cycle PSD criterion. -/

namespace Reg.D5.S3.FiniteGroups.GroupAlgebra.PentagonCirculant

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.FiniteGroups.GroupAlgebra.PentagonCirculant

noncomputable section

/-- The square readout uses the coefficient ring's own multiplication. -/
abbrev SquareParams.{u} := Σ R : Type u, CommRing R

abbrev squareSignature.{u} : Signature.{u + 1, u, 0, u, 0} where
  Params := SquareParams.{u}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actualSquare.{u} : Realization squareSignature.{u} :=
  realize squareSignature.{u} (fun _ p x => letI := p.2; x ^ (2 : ℕ)) (fun e => nomatch e)

def constantSquare.{u} (n : ℤ) : Realization squareSignature.{u} :=
  realize squareSignature.{u} (fun _ p _ => letI := p.2; n) (fun e => nomatch e)

abbrev AuditInt.{u} := ULift.{u} ℤ

instance instAuditIntOrder.{u} : IsStrictOrderedRing AuditInt.{u} :=
  Function.Injective.isStrictOrderedRing ULift.down
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl

instance instAuditIntStar.{u} : StarRing AuditInt.{u} := starRingOfComm
instance instAuditIntTrivialStar.{u} : TrivialStar AuditInt.{u} := ⟨fun _ => rfl⟩

theorem square_dependence.{u} : ObservationalDependence squareSignature.{u} actualSquare.{u} := by
  intro i
  cases i
  refine ⟨⟨AuditInt.{u}, inferInstance⟩, 0, 1, ?_⟩
  decide

private abbrev circulantArena.{u} : Arena.{u + 1, u, 0, u, 0} where
  signature := squareSignature.{u}
  Law F := ∀ {R : Type u} [ir : CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [StarRing R] [TrivialStar R] (t : R),
    (pentagonCirculant t).PosSemidef ↔ 0 ≤ 1 + 2 * t ∧ F.readout () ⟨R, ir⟩ t + t ≤ 1

private theorem circulantRejected.{u} :
    ¬ circulantArena.{u}.Law (constantSquare 2) := by
  intro h
  have h₀ := (pentagonCirculant_posSemidef_iff (0 : AuditInt.{u})).2 (by decide)
  have bad := ((h (0 : AuditInt.{u})).1 h₀).2
  exact (by decide : ¬ ((2 : AuditInt.{u}) + 0 ≤ 1)) bad

def pentagonCirculant_posSemidef_iffFamily.{u} :
    Registration circulantArena.{u} (type_of% @_root_.D5.S3.FiniteGroups.GroupAlgebra.PentagonCirculant.pentagonCirculant_posSemidef_iff.{u}) where
  actual := actualSquare
  bridge := Iff.rfl
  variation := ⟨@pentagonCirculant_posSemidef_iff, (constantSquare 2), @circulantRejected.{u}⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨(constantSquare 2), fun j hj => (hj (Subsingleton.elim j i)).elim,
        rfl, @circulantRejected.{u}⟩
    · intro e
      exact nomatch e
  dependence := square_dependence

def pentagonCirculant_posSemidef_iffRegistration.{u} :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.FiniteGroups.GroupAlgebra.PentagonCirculant.pentagonCirculant_posSemidef_iff.{u})
      (Realization squareSignature.{u}) (Type (u + 1)) Unit where
  unitName := `D5.S3.FiniteGroups.GroupAlgebra.PentagonCirculant.pentagonCirculant_posSemidef_iff.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.GroupAlgebra.PentagonCirculant.pentagonCirculant_posSemidef_iffFamily
  realizationSource := none
  generated := false
  arena := .source ⟨circulantArena.{u}⟩
  objectArena := .source ⟨circulantArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source circulantArena.{u} ⟨pentagonCirculant_posSemidef_iffFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize squareSignature.{u} (fun _ p x => letI := p.2; x ^ (2 : ℕ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.GroupAlgebra.PentagonCirculant
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "arg",
        "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end
end Reg.D5.S3.FiniteGroups.GroupAlgebra.PentagonCirculant
