import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.Additive.HouZhaoTernaryPlaneRange
import Reg.Support.SingleDependentReadout

/-! The minimum weight of the code associated to the sum-free map is the readout. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Arith.Additive.HouZhaoTernaryPlaneRange

open _root_.D5.S3.Arith.Additive.HouZhaoTernaryPlaneRange (ternary_plane_range)
open _root_.D5.S3.Arith.Additive.HouZhaoTernaryPlaneRange (three_coefficients ternary_univ)
open _root_.D5.S3.Arith.SumFreeCodeDimensionRefutation (V codeDim)
open _root_.D5.S3.Arith.SumFreeCodeMinimumWeightRefutation (SumFree minimumWeight)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => V 2 → V 2) (fun _ => ℕ∞)

def actual : Realization signature :=
  realize signature (fun _ _ h => minimumWeight (ZMod 3) 2 1 h) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law family := ∀ (k : ℕ) (d : ℕ∞),
    (∃ h : V 2 → V 2, SumFree (ZMod 3) 1 h ∧
      codeDim 2 1 h = k ∧ family.readout () () h = d) ↔
      (k, d) = (4, 4) ∨ (k, d) = (4, 5) ∨ (k, d) = (5, 4)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, _, _, hweight⟩ := (law 4 4).mpr (Or.inl rfl)
  change (0 : ℕ∞) = 4 at hweight
  exact (by decide : (0 : ℕ∞) ≠ 4) hweight

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  obtain ⟨h₄, _, _, hweight₄⟩ := (ternary_plane_range 4 4).mpr (Or.inl rfl)
  obtain ⟨h₅, _, _, hweight₅⟩ := (ternary_plane_range 4 5).mpr (Or.inr (Or.inl rfl))
  refine ⟨(), h₄, h₅, ?_⟩
  change minimumWeight (ZMod 3) 2 1 h₄ ≠ minimumWeight (ZMod 3) 2 1 h₅
  rw [hweight₄, hweight₅]
  decide

def evidence : Registration arena (type_of% @ternary_plane_range) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨ternary_plane_range, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ternary_plane_range) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Additive.HouZhaoTernaryPlaneRange.ternary_plane_range.__information_unit
  realizationName := `Reg.D5.S3.Arith.Additive.HouZhaoTernaryPlaneRange.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ h => minimumWeight (ZMod 3) 2 1 h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.HouZhaoTernaryPlaneRange
    definition := none
    coordinates := #[]
    readouts := #[{
      -- Under k, d, and the existential witness, select the left side of the weight equality.
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace ThreeCoefficients

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (ZMod 3) (fun _ => ZMod 3) (fun _ => ZMod 3)

def actual : Realization signature :=
  realize signature (fun _ b c => b + c) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law family := ∀ a b c : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    a + family.readout () b c = 0 → a = b ∧ a = c

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law 1 1 2 (by decide) (by decide) (by decide) (by decide)
  exact (by decide : (1 : ZMod 3) ≠ 2) h.2

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  exact ⟨0, 0, 1, by decide⟩

def evidence : Registration arena (type_of% @three_coefficients) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨three_coefficients, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_coefficients) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Arith.Additive.HouZhaoTernaryPlaneRange.three_coefficients "__information_unit"
  realizationName := `Reg.D5.S3.Arith.Additive.HouZhaoTernaryPlaneRange.ThreeCoefficients.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ b c => b + c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.HouZhaoTernaryPlaneRange
    definition := none
    coordinates := #[1]
    readouts := #[{
      -- Select the inner sum b + c in the last hypothesis.
      path := #["body", "body", "body", "body", "body", "body", "domain", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ThreeCoefficients

namespace TernaryUniv

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ZMod 3) (fun _ => Finset (ZMod 3))

def actual : Realization signature :=
  realize signature (fun _ _ a => insert a {1, 2}) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law family := Finset.univ = family.readout () () 0

private theorem rejected_law : ¬ arena.Law rejected := by
  change (Finset.univ : Finset (ZMod 3)) ≠ ∅
  decide

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  exact ⟨(), 0, 1, by decide⟩

def evidence : Registration arena (type_of% @ternary_univ) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨ternary_univ, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ternary_univ) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Arith.Additive.HouZhaoTernaryPlaneRange.ternary_univ "__information_unit"
  realizationName := `Reg.D5.S3.Arith.Additive.HouZhaoTernaryPlaneRange.TernaryUniv.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ a => insert a {1, 2}) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.HouZhaoTernaryPlaneRange
    definition := none
    coordinates := #[]
    readouts := #[{
      -- Select the right-hand set and abstract its first inserted element.
      path := #["arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TernaryUniv

end Reg.D5.S3.Arith.Additive.HouZhaoTernaryPlaneRange
