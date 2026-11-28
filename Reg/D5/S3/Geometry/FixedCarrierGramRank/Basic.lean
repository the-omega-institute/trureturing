import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.FixedCarrierGramRank.Basic
import Mathlib.Tactic.NormNum

/-! Perturb the coefficient of the linear contrast term in the reflected Gram form. -/

namespace Reg.D5.S3.Geometry.FixedCarrierGramRank.Basic

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Omega.Geometry.FixedCarrierGramRank
open LeanInformationAudit
open scoped Matrix

set_option autoImplicit false

noncomputable section

universe u

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℚ) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ c => c) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ c => c + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {G : Type u} [AddCommGroup G] {K : G → G → ℚ},
    (∀ x y, K x y = K y x) →
    (∀ x y z, K (x + z) (y + z) = K x y) →
    (∀ x, K x x = 1) → ∀ (g h : G) (c : ℚ),
    gramQuadratic K ![0, g, h, g - h] ![1, -1, -c, c] =
      2 * (1 - K 0 g) - 4 * R.readout () () c * (K 0 h - K g h) +
        2 * c ^ 2 * (1 - K 0 (g - h - h))

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  let K (x y : ULift.{u} ℤ) : ℚ := if x = y then 1 else 0
  have hsymm (x y : ULift.{u} ℤ) : K x y = K y x := by simp [K, eq_comm]
  have htrans (x y z : ULift.{u} ℤ) : K (x + z) (y + z) = K x y := by simp [K]
  have hnorm (x : ULift.{u} ℤ) : K x x = 1 := by simp [K]
  have h := law (K := K) hsymm htrans hnorm 1 0 0
  change gramQuadratic K ![0, 1, 0, 1 - 0] ![1, -1, -(0 : ℚ), 0] =
    2 * (1 - K 0 1) - 4 * (0 + 1) * (K 0 0 - K 1 0) +
      2 * 0 ^ 2 * (1 - K 0 (1 - 0 - 0)) at h
  rw [reflected_gram_quadratic hsymm htrans hnorm] at h
  have hne : (1 : ULift.{u} ℤ) ≠ 0 := by
    intro he
    have := congrArg ULift.down he
    norm_num at this
  norm_num [K, hne, Ne.symm hne] at h

def family : Registration arena.{u} (type_of% @reflected_gram_quadratic.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reflected_gram_quadratic, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := fun _ => ⟨(), 0, 1, by
    change (0 : ℚ) ≠ 1
    norm_num⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reflected_gram_quadratic.{u}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Basic.unit
  realizationName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Basic.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Basic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.FixedCarrierGramRank.Basic
