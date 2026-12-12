import D5.S3.HilbertOperators.WeakInnerProductDefect
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Module.ULift

/-! Registration of the squared inner-product defect. -/

set_option autoImplicit false

open Filter Topology

namespace Reg.D5.S3.HilbertOperators.WeakInnerProductDefect

open _root_.D5.S3.HilbertOperators.WeakInnerProductDefect
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

noncomputable section

private abbrev signature : Signature.{u+1,0,0,0,0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature Problem.{u}
    (fun p => p.K) (fun _ => ℝ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p c => readout p c) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena.{u+1,0,0,0,0} where
  signature := signature
  Law R :=
    let observe := R.readout ()
    ∀ (p : Problem.{u}) (c : p.K),
      letI := p.scalar
      letI := p.normed
      letI := p.space
      p.l.NeBot →
      (∀ z, Tendsto (fun i => inner p.K (p.x i) z) p.l (𝓝 (inner p.K p.a z))) →
      (∀ z, Tendsto (fun i => inner p.K z (p.y i)) p.l (𝓝 (inner p.K z p.b))) →
      Tendsto (fun i => ‖p.x i‖ ^ 2) p.l (𝓝 p.A) →
      Tendsto (fun i => ‖p.y i‖ ^ 2) p.l (𝓝 p.B) →
      Tendsto (fun i => inner p.K (p.x i) (p.y i)) p.l (𝓝 c) →
      observe p c ≤ (p.A - ‖p.a‖ ^ 2) * (p.B - ‖p.b‖ ^ 2)

local instance liftedRealInner : InnerProductSpace ℝ (ULift.{u} ℝ) where
  inner x y := inner ℝ x.down y.down
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner x.down
  conj_inner_symm x y := inner_conj_symm x.down y.down
  add_left x y z := inner_add_left x.down y.down z.down
  smul_left x y r := inner_smul_left x.down y.down r

private abbrev sample : Problem.{u} where
  K := ℝ
  E := ULift.{u} ℝ
  I := ULift.{u} Unit
  l := pure ⟨()⟩
  x := fun _ => 0
  y := fun _ => 0
  a := 0
  b := 0
  A := 0
  B := 0

private theorem erased_fails : ¬ arena.{u}.Law erased.{u} := by
  intro h
  have hbad := h sample.{u} 0 (by infer_instance)
    (by intro z; simp [sample])
    (by intro z; simp [sample])
    (by simp [sample])
    (by simp [sample])
    (by simp [sample])
  change (1 : ℝ) ≤ (0 - ‖(0 : ULift.{u} ℝ)‖ ^ 2) *
      (0 - ‖(0 : ULift.{u} ℝ)‖ ^ 2) at hbad
  norm_num at hbad

private theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro _
  refine ⟨sample.{u}, 0, 1, ?_⟩
  change readout sample.{u} 0 ≠ readout sample.{u} 1
  change ‖(0 : ℝ) - inner ℝ (0 : ULift.{u} ℝ) 0‖ ^ 2 ≠
    ‖(1 : ℝ) - inner ℝ (0 : ULift.{u} ℝ) 0‖ ^ 2
  norm_num

def source : Registration arena.{u} (type_of% @weak_inner_product_defect.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weak_inner_product_defect.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weak_inner_product_defect.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.HilbertOperators.WeakInnerProductDefect.weak_inner_product_defect.__information_unit
  realizationName := `Reg.D5.S3.HilbertOperators.WeakInnerProductDefect.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p c => readout p c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HilbertOperators.WeakInnerProductDefect
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.HilbertOperators.WeakInnerProductDefect
