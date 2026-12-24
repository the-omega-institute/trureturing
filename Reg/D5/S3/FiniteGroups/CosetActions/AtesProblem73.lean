import LeanInformationAuditInterface.Contract.Registration
import D5.S3.FiniteGroups.CosetActions.AtesProblem73
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.ZMod.Basic

/-! Observe the output displacement in (H1) as the input varies with the
group, subgroup, output family and right-coset state held fixed. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.FiniteGroups.CosetActions.AtesProblem73

open LeanInformationAudit MulOpposite
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.FiniteGroups.CosetActions.AtesProblem73 (problem7_3)
open scoped Pointwise

noncomputable section
universe u

abbrev SourceData :=
  Σ G : Type u, Σ groupG : Group G, Σ H : @Subgroup G groupG,
    Σ _ : Quotient (@QuotientGroup.rightRel G groupG H) → G → G,
      Quotient (@QuotientGroup.rightRel G groupG H)

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature SourceData.{u} (fun p => p.1) (fun p => p.1)

def actual : Realization signature.{u} :=
  realize signature (fun _ p g => by
    letI := p.2.1
    exact p.2.2.2.1 p.2.2.2.2 g * g⁻¹) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ g => g) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {G : Type u} [groupG : Group G] (H : Subgroup G)
    (θ : Quotient (QuotientGroup.rightRel H) → G → G)
    (_hOther : ∀ a u b : G, op b • (H : Set G) ≠ op a • (H : Set G) →
      b * (θ (Quotient.mk (QuotientGroup.rightRel H) a) u * u⁻¹) * b⁻¹ ∈ H),
    (∀ (x : Quotient (QuotientGroup.rightRel H)) (u : G),
      r.readout () ⟨G, groupG, H, θ, x⟩ u ∈ H.normalCore) ∧
      (∀ u : G, θ (Quotient.mk (QuotientGroup.rightRel H) 1) u ∈ op u • (H : Set G))

private abbrev Two := ULift.{u} (Multiplicative (ZMod 2))

private def other : Two.{u} := ULift.up (Multiplicative.ofAdd 1)

private theorem other_ne_one : (other : Two.{u}) ≠ 1 := by
  intro h
  have h' := congrArg (fun g : Two.{u} => Multiplicative.toAdd g.down) h
  change (1 : ZMod 2) = 0 at h'
  exact one_ne_zero h'

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let K : Subgroup Two.{u} := ⊥
  have hOther : ∀ a g b : Two.{u}, op b • (K : Set Two.{u}) ≠ op a • (K : Set Two.{u}) →
      b * (g * g⁻¹) * b⁻¹ ∈ K := by
    intro _ g b _
    simpa only [mul_inv_cancel, mul_one] using (K.one_mem : (1 : Two.{u}) ∈ K)
  have hCore : other ∈ K.normalCore :=
    (h K (fun _ g => g) hOther).1 (Quotient.mk (QuotientGroup.rightRel K) 1) other
  exact other_ne_one (Subgroup.mem_bot.mp (K.normalCore_le hCore))

def sourceRegistration : Registration arena.{u} (type_of% (@problem7_3.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@problem7_3.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := by
    intro _
    let K : Subgroup Two.{u} := ⊤
    refine ⟨⟨Two.{u}, inferInstance, K, (fun _ _ => 1), Quotient.mk (QuotientGroup.rightRel K) 1⟩,
      other, 1, ?_⟩
    change (1 : Two.{u}) * other⁻¹ ≠ 1 * (1 : Two.{u})⁻¹
    simp only [one_mul, inv_one]
    intro h
    apply other_ne_one
    simpa only [inv_inv, inv_one] using congrArg (fun g : Two.{u} => g⁻¹) h

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@problem7_3.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.FiniteGroups.CosetActions.AtesProblem73.problem7_3.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.CosetActions.AtesProblem73.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p g => by
    letI := p.2.1
    exact p.2.2.2.1 p.2.2.2.2 g * g⁻¹) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.CosetActions.AtesProblem73
    definition := none
    coordinates := #[0, 2, 3, 5]
    -- The element of the normal-core membership in the first conjunct.
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.FiniteGroups.CosetActions.AtesProblem73
