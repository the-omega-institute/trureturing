import D5.S3.HilbertOperators.TimeStampedRecordCocycle
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped InnerProductSpace

namespace Reg.D5.S3.HilbertOperators.TimeStampedRecordCocycle

open _root_.D5.S3.HilbertOperators.TimeStampedRecordCocycle
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u
noncomputable section

private abbrev signature : Signature.{u+1,u,0,u,0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature Problem.{u}
    (fun p => ℝ × ℝ × WithLp 2 (p.H × p.K)) (fun p => WithLp 2 (p.H × p.K))

private def actual : Realization signature.{u} :=
  realize signature (fun _ p q => readout p q) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena.{u+1,u,0,u,0} where
  signature := signature
  Law R :=
    ∀ p : Problem.{u},
      let observe := R.readout () p
      (∀ t x, p.V t t x = x) →
      (∀ s r t, s ≤ r → r ≤ t → ∀ x, p.V t r (p.V r s x) = p.V t s x) →
      (∀ s r t, s ≤ r → r ≤ t → ∀ x,
        p.R t s x = p.R r s x + p.R t r (p.V r s x)) →
      (∀ s t, s ≤ t → ∀ x, ‖p.V t s x‖ ^ 2 + ‖p.R t s x‖ ^ 2 = ‖x‖ ^ 2) →
      (∀ s t, s ≤ t → ∀ f, p.P t (p.P s f) = p.P s f) →
      (∀ t f g, ⟪p.P t f, g⟫_ℂ = ⟪f, p.P t g⟫_ℂ) →
      (∀ s t, s ≤ t → ∀ x, p.P t (p.R t s x) = p.R t s x ∧ p.P s (p.R t s x) = 0) →
      (∀ f, Continuous (fun t => p.P t f)) →
      (∀ x, Continuous (fun q : OrderedTimes => p.V q.val.2 q.val.1 x)) →
      (∀ s t, s ≤ t → ∀ z : WithLp 2 (p.H × p.K),
        ‖observe (s,t,z)‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖p.P s z.snd‖ ^ 2) ∧
      (∀ s t, s ≤ t → ∀ z : WithLp 2 (p.H × p.K),
        p.P t (observe (s,t,z)).snd = (observe (s,t,z)).snd) ∧
      (∀ t (z : WithLp 2 (p.H × p.K)),
        observe (t,t,z) = WithLp.toLp 2 (z.fst, p.P t z.snd)) ∧
      (∀ s r t, s ≤ r → r ≤ t → ∀ z : WithLp 2 (p.H × p.K),
        observe (r,t,observe (s,r,z)) = observe (s,t,z)) ∧
      (∀ z : WithLp 2 (p.H × p.K),
        Continuous (fun q : OrderedTimes => observe (q.val.1,q.val.2,z)))

private abbrev E := EuclideanSpace ℂ (ULift.{u} Unit)

private abbrev sample : Problem.{u} where
  H := E.{u}
  K := E.{u}
  P := fun _ => 0
  V := fun _ _ => ContinuousLinearMap.id ℂ E.{u}
  R := fun _ _ => 0

private noncomputable def initial : WithLp 2 (sample.{u}.H × sample.{u}.K) :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun _ : ULift.{u} Unit => (1 : ℂ)), 0)

private theorem erased_fails : ¬ arena.{u}.Law erased.{u} := by
  intro h
  have hb := h sample.{u}
    (by intro t x; rfl)
    (by intro s r t hsr hrt x; rfl)
    (by intro s r t hsr hrt x; simp)
    (by intro s t hst x; simp)
    (by intro s t hst f; simp)
    (by intro t f g; simp)
    (by intro s t hst x; simp)
    (by intro f; simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : E.{u})) ))
    (by intro x; exact continuous_const)
  have hz := hb.2.2.1 0 initial.{u}
  change (0 : WithLp 2 (E.{u} × E.{u})) = WithLp.toLp 2 ((initial.{u}).fst, 0) at hz
  have hv := congrArg (fun z : WithLp 2 (E.{u} × E.{u}) => z.fst (ULift.up ())) hz
  simp [initial] at hv

private theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro _
  refine ⟨sample.{u}, (0,0,0), (0,0,initial.{u}), ?_⟩
  change readout sample.{u} (0,0,0) ≠ readout sample.{u} (0,0,initial.{u})
  intro h
  have hv := congrArg (fun z : WithLp 2 (E.{u} × E.{u}) => z.fst (ULift.up ())) h
  simp [readout, sample, initial] at hv

def source : Registration arena.{u} (type_of% @continuous_record_cocycle.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@continuous_record_cocycle.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@continuous_record_cocycle.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.HilbertOperators.TimeStampedRecordCocycle.continuous_record_cocycle.__information_unit
  realizationName := `Reg.D5.S3.HilbertOperators.TimeStampedRecordCocycle.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p q => readout p q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HilbertOperators.TimeStampedRecordCocycle
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.HilbertOperators.TimeStampedRecordCocycle
