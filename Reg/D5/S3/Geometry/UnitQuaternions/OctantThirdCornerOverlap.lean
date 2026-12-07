import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.OctantThirdCornerOverlap
import Reg.Support.SingleDependentReadout

/-! The integer upper-bound comparison depends on the squared dot-product numerator. -/

namespace Reg.D5.S3.Geometry.UnitQuaternions.OctantThirdCornerOverlap

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Geometry.UnitQuaternions.OctantThirdCornerOverlap
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

abbrev signature : Signature :=
  SingleDependentReadout.signature Unit (fun _ => Int) (fun _ => Int → Int)

def actual : Realization signature :=
  realize signature (fun _ _ p q => overlapNum p q) (fun e => nomatch e)

def unitOverlap : Realization signature :=
  realize signature (fun _ _ p q => overlapDen p q) (fun e => nomatch e)

/-- The source law observes the numerator in the universal upper-bound comparison.
The budget, interval, primitivity, denominator and attainment clauses have their
original meaning. -/
abbrev arena : Arena where
  signature := signature
  Law r := ∀ B : Nat, 0 < B →
    ∃ n : Nat, fibHeight n ≤ B ∧ B < fibHeight (n + 1) ∧
      0 < fibHeight n ∧ (∀ d : Nat, d ∣ Nat.fib n → d ∣ Nat.fib (n + 1) → d = 1) ∧
      (∀ p q : Int, (p ≠ 0 ∨ q ≠ 0) → height p q ≤ (B : Int) →
        0 < overlapDen p q ∧
        r.readout () () p q * (81 * (fibHeight n : Int)^2 - 64) ≤
          (80 * (fibHeight n : Int)^2 - 64) * overlapDen p q) ∧
      (let p : Int := Nat.fib n
       let q : Int := Nat.fib (n + 1)
       let h : Int := fibHeight n
       overlapNum p q = 80 * h^2 - 64 ∧ overlapDen p q = 81 * h^2 - 64 ∧
         overlapNum p q * (81 * h^2 - 64) = (80 * h^2 - 64) * overlapDen p q)

private theorem unit_overlap_fails : ¬ arena.Law unitOverlap := by
  intro law
  obtain ⟨n, _, _, hpos, _, upper, _⟩ := law 1 (by decide)
  have hh : 0 < (fibHeight n : Int) := by omega
  have hs : 0 < (fibHeight n : Int) * (fibHeight n : Int) := Int.mul_pos hh hh
  have bound := (upper 0 1 (Or.inr (by decide)) (by decide)).2
  change (17 : Int) * (81 * (fibHeight n : Int)^2 - 64) ≤
    (80 * (fibHeight n : Int)^2 - 64) * 17 at bound
  grind

private theorem actual_depends_on_address : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro same
  have impossible := congrFun same 1
  change (16 : Int) = 256 at impossible
  omega

def evidence : Registration arena (type_of% (@every_budget)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨every_budget, unitOverlap, unit_overlap_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual unitOverlap unit_overlap_fails
  dependence := actual_depends_on_address

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@every_budget) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OctantThirdCornerOverlap.every_budget.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OctantThirdCornerOverlap.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p q => overlapNum p q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OctantThirdCornerOverlap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "arg", "arg", "arg", "fn", "arg",
        "body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.UnitQuaternions.OctantThirdCornerOverlap
