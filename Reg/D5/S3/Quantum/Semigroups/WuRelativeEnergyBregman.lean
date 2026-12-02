import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Semigroups.WuRelativeEnergyBregman

/-! Source-bound comparison of the normalized-resolvent remainder and its lower bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.Semigroups.WuRelativeEnergyBregman

open Matrix LeanInformationAudit
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.WuRelativeEnergyBregman

universe u

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ x y => ¬ x ≤ y) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law W := ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (S T B C : Mat ι)
      (_hS : S.IsHermitian) (_hT : T.IsHermitian) {d : ℝ}
      (_hd : 0 ≤ d) (_hd4 : d ≤ 1 / 4) (_hSn : ‖S‖ ≤ d) (_hTn : ‖T‖ ≤ d),
    W.readout () () (((1 + d)⁻¹) ^ 2 * hsNorm C ^ 2 -
        4 * ‖B‖ * hsNorm C * (hsNorm S + hsNorm T) -
        ‖B‖ ^ 2 * (hsNorm S ^ 2 + hsNorm T ^ 2)) (remainder S T B C)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let Z : Mat PUnit.{u+1} := 0
  have hZ : Z.IsHermitian := Matrix.isHermitian_zero
  have hz : ‖Z‖ ≤ (0 : ℝ) := by simp [Z]
  have hd4 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  exact (h Z Z Z Z hZ hZ le_rfl hd4 hz hz) (remainder_lower Z Z Z Z hZ hZ le_rfl hd4 hz hz)

def lowerReadout : Registration arena.{u} (type_of% @remainder_lower.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@remainder_lower.{u}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    intro hreadout
    exact (not_le.mpr zero_lt_one : ¬ (1 : ℝ) ≤ 0) (Eq.mp (congrFun hreadout 0) le_rfl)

def lowerAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@remainder_lower.{u}) (Realization signature) Unit Unit where
  unitName := `WuRelativeEnergyBregman.remainder_lower.audit
  realizationName := `Reg.D5.S3.Quantum.Semigroups.WuRelativeEnergyBregman.lowerReadout
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨lowerReadout⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Semigroups.WuRelativeEnergyBregman
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Semigroups.WuRelativeEnergyBregman
