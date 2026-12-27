import D5.S3.Algebra.ChebyshevOddFactors
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the ring in the factorizations of the Chebyshev polynomial of degree five. The
rejected realization replaces every product in one polynomial value by zero. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Algebra.ChebyshevOddFactors

open _root_.D5.S3.Algebra.ChebyshevOddFactors
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (CommRingOps intRing intRingLaws)
open Omega.Chebyshev (T)

noncomputable section

private abbrev Params := Σ A : Type, A → A → Prop

private abbrev ringSig : Signature :=
  signature Params (fun p => CommRingOps p.1 p.2) (fun p => CommRingOps p.1 p.2)

private def ringActual : Realization ringSig :=
  realize ringSig (fun _ _ s => s) (fun e => nomatch e)

/-- Every product is replaced by zero. -/
private def ringRejected : Realization ringSig :=
  realize ringSig (fun _ _ r => ⟨r.constant, r.add, fun _ _ => r.zero, r.neg⟩)
    (fun e => nomatch e)

private theorem ring_dependence : ObservationalDependence ringSig ringActual := by
  intro _
  exact ⟨⟨Int, @Omega.Eq Int⟩, intRing, ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩,
    fun h => absurd (show (1 : Int) = 0 from congrArg (fun r => r.constant true) h) (by decide)⟩

namespace FifthSquareFactors

private abbrev arena : Arena where
  signature := ringSig
  Law R := ∀ {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation) (_ : r.Laws)
      (x : A),
      Omega.And
        (r.eqv
          (r.add (T (R.readout () ⟨A, relation⟩ r) x Omega.Nat.zero.succ.succ.succ.succ.succ) r.one)
          (r.mul (r.add x r.one)
            (r.square
              (r.sub (r.sub (r.mul (r.square r.two) (r.square x)) (r.mul r.two x)) r.one))))
        (r.eqv (r.sub (T r x Omega.Nat.zero.succ.succ.succ.succ.succ) r.one)
          (r.mul (r.sub x r.one)
            (r.square
              (r.sub (r.add (r.mul (r.square r.two) (r.square x)) (r.mul r.two x)) r.one))))

private theorem rejected_law : ¬ arena.Law ringRejected := fun h =>
  absurd (show (1 : Int) = 2 from (h intRing intRingLaws 1).1) (by decide)

def source : Registration arena (type_of% @fifth_square_factors) where
  actual := ringActual
  bridge := Iff.rfl
  variation := ⟨@fifth_square_factors, ringRejected, rejected_law⟩
  sensitivity := sensitivity arena.Law ringActual ringRejected rejected_law
  dependence := ring_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fifth_square_factors) (Realization ringSig) Unit Unit where
  unitName := .str ``fifth_square_factors "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ringSig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.ChebyshevOddFactors
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn",
        "arg", "fn", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FifthSquareFactors

end

end Reg.D5.S3.Algebra.ChebyshevOddFactors
