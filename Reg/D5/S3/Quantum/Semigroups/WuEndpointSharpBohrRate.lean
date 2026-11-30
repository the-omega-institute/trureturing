import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Semigroups.WuEndpointSharpBohrRate

/-! Source-bound observation of the sharp finite-degree Bohr comparison. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.Semigroups.WuEndpointSharpBohrRate

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Semigroups.WuEndpointSharpBohrRate

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ x y => ¬ x ≤ y) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law W := ∀ {p q β ℓ v : ℝ} (_hp : 1 < p) (_hpq : p < q)
      (_hβ : 0 ≤ β) (_hℓ : 2 ≤ ℓ) (_hv : 0 ≤ v) (_hvβ : v ≤ ℓ * β),
    W.readout () () (G p q v) (ℓ * G p q β - (ℓ - 1) * K p q β)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hp : (1 : ℝ) < 2 := by norm_num
  have hpq : (2 : ℝ) < 3 := by norm_num
  have hvβ : (0 : ℝ) ≤ 2 * 0 := by simp
  exact (h hp hpq le_rfl le_rfl le_rfl hvβ)
    (endpoint_bound hp hpq le_rfl le_rfl le_rfl hvβ)

def boundReadout : Registration arena (type_of% @endpoint_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@endpoint_bound, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    intro hreadout
    exact (not_le.mpr zero_lt_one : ¬ (1 : ℝ) ≤ 0) (Eq.mp (congrFun hreadout 0) le_rfl)

def boundAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@endpoint_bound) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Semigroups.WuEndpointSharpBohrRate.endpoint_bound.audit
  realizationName := `Reg.D5.S3.Quantum.Semigroups.WuEndpointSharpBohrRate.boundReadout
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨boundReadout⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Semigroups.WuEndpointSharpBohrRate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Semigroups.WuEndpointSharpBohrRate
