import D5.S3.Analysis.HayouDensityRefutation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the distance function in the least-distance clause. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Analysis.HayouDensityRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Set

namespace Reg.D5.S3.Analysis.HayouDensityRefutation

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ
    (fun d => ↥(CubeL2 d)) (fun d => CubeL2 d → ℝ)

private def actual : Realization signature :=
  realize signature (fun (_ : Unit) (d : ℕ) (w : CubeL2 d) => dist w) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun (_ : Unit) (d : ℕ) (_ _ : CubeL2 d) => (0 : ℝ))
    (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ (d : ℕ) (hd : 2 ≤ d),
    (¬ Dense (networkClass d)) ∧
      IsLeast (R.readout () d (witness hd) '' networkClass d) (1 / 12) ∧
      (0 : CubeL2 d) ∈ networkClass d ∧ dist (witness hd) 0 = 1 / 12

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  have hd : 2 ≤ (2 : ℕ) := le_rfl
  have hzero : (0 : ℝ) ∈ (rejected.readout () 2 (witness hd) '' networkClass 2) :=
    ⟨0, (networkClass_separation 2 hd).2.2.1, rfl⟩
  have hbound := (h 2 hd).2.1.2 hzero
  change (1 / 12 : ℝ) ≤ 0 at hbound
  norm_num at hbound

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  have hd : 2 ≤ (2 : ℕ) := le_rfl
  refine ⟨2, witness hd, (0 : CubeL2 2), ?_⟩
  intro he
  have hdist := congrFun he (0 : CubeL2 2)
  change dist (witness hd) (0 : CubeL2 2) = dist (0 : CubeL2 2) 0 at hdist
  rw [(networkClass_separation 2 hd).2.2.2, dist_self] at hdist
  norm_num at hdist

def sourceRegistration : Registration arena (type_of% @networkClass_separation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@networkClass_separation, rejected, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejectedLaw
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@networkClass_separation) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analysis.HayouDensityRefutation.networkClass_separation.__information_unit
  realizationName := `Reg.D5.S3.Analysis.HayouDensityRefutation.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun (_ : Unit) (d : ℕ) (w : CubeL2 d) => dist w)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-equivalence certificate supplies the escape origin.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.HayouDensityRefutation
    definition := none
    coordinates := #[0]
    readouts := #[{
      -- Select dist (witness hd) in the image and abstract the center.
      path := #["body", "body", "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analysis.HayouDensityRefutation
