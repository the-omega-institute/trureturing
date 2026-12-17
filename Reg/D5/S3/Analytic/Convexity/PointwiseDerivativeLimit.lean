import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Convexity.PointwiseDerivativeLimit
import Reg.Support.DependentFamily

open _root_.D5.S3.Analytic.Convexity.PointwiseDerivativeLimit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Filter LeanInformationAudit Set
open scoped Topology

namespace Reg.D5.S3.Analytic.Convexity.PointwiseDerivativeLimit

noncomputable section
universe u

/-- The index type, evaluation point and function family parameterize the derivative readout. -/
abbrev signature : Signature where
  Params := Σ ι : Type u, Σ _x : ℝ, ι → ℝ → ℝ
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p i => deriv (p.2.2 i) p.2.1) (fun e => nomatch e)

private def changed : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature.{u}
  Law R := ∀ {ι : Type u} {l : Filter ι} {S : Set ℝ} {x : ℝ}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} (_hx : x ∈ interior S)
    (_hF : ∀ᶠ i in l, ConvexOn ℝ S (F i) ∧ DifferentiableAt ℝ (F i) x)
    (_hlim : ∀ y ∈ S, Tendsto (fun i => F i y) l (𝓝 (f y)))
    (_hf : DifferentiableAt ℝ f x),
    Tendsto (fun i => R.readout () ⟨ι, x, F⟩ i) l (𝓝 (deriv f x))

private theorem changed_fails : ¬ arena.{u}.Law changed := by
  intro h
  have hwrong := h (ι := ULift.{u} Unit) (l := pure ⟨()⟩) (S := univ) (x := 0)
    (F := fun _ _ => 0) (f := fun _ => 0)
    (by simp) (Filter.Eventually.of_forall fun _ =>
      ⟨convexOn_const 0 convex_univ, differentiableAt_const 0⟩)
    (fun _ _ => tendsto_const_nhds) (differentiableAt_const 0)
  simp [changed, realize] at hwrong

private theorem actual_dependence : ObservationalDependence signature.{u} actual := by
  intro role
  let F (i : ULift.{u} Bool) : ℝ → ℝ := if i.down then id else fun _ => 0
  refine ⟨⟨ULift.{u} Bool, 0, F⟩, ⟨false⟩, ⟨true⟩, ?_⟩
  simp [actual, realize, F]

def family : Registration arena.{u} (type_of% (@tendsto_deriv_of_convexOn.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tendsto_deriv_of_convexOn.{u}, changed, changed_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨changed, ?_, ?_, changed_fails⟩
      · intro other h
        exact (h (@Subsingleton.elim Unit inferInstance other role)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := actual_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@tendsto_deriv_of_convexOn.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Analytic.Convexity.PointwiseDerivativeLimit.tendsto_deriv_of_convexOn.audit
  realizationName := `Reg.D5.S3.Analytic.Convexity.PointwiseDerivativeLimit.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p i => deriv (p.2.2 i) p.2.1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Convexity.PointwiseDerivativeLimit
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analytic.Convexity.PointwiseDerivativeLimit
