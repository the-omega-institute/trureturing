import D5.S3.Quantum.Recovery.ProjectiveTwist.OrientedAnchorFeasibility
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Data.Rat.Defs
import Mathlib.Order.ULift
import Mathlib.Algebra.Order.Field.Rat

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.OrientedAnchorFeasibility.ImagProbe
open OrientedTriangle
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
universe u

private abbrev Params := Σ F : Type u, Field F
private abbrev sig : Signature where
  Params := Params.{u}
  State F := F.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ F := F.1 → F.1 → F.1 → F.1
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig.{u} :=
  realize sig (fun _ F a => @imagCycle F.1 F.2 a) (fun e => nomatch e)
private def rejected : Realization sig.{u} :=
  realize sig (fun _ F _ _ _ _ => (letI := F.2; (0 : F.1))) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig.{u}
  Law V := ∀ {R : Type u} [Field R] (a b x y : R),
    V.readout () ⟨R,inferInstance⟩ a b x y = det a b x y*y
private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let F := ULift.{u} ℚ
  have he := h (R := F) 1 2 0 1
  change (0 : F) = det 1 2 0 1 * 1 at he
  norm_num [det] at he
private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro i
  let F := ULift.{u} ℚ
  refine ⟨⟨F,inferInstance⟩, 1, 2, ?_⟩
  intro h
  have he := congrFun (congrFun (congrFun h 2) 0) 1
  change imagCycle (1 : F) 2 0 1 = imagCycle 2 2 0 1 at he
  rw [imaginary_cycle_exact, imaginary_cycle_exact] at he
  norm_num [det] at he
  exact (by decide : (1 : ℚ) ≠ 3) (congrArg ULift.down he)

def family : Registration arena.{u} (type_of% @imaginary_cycle_exact.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@imaginary_cycle_exact, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@imaginary_cycle_exact.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `OrientedTriangle.imaginary_cycle_exact.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.OrientedAnchorFeasibility.ImagProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ F a => @imagCycle F.1 F.2 a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.ProjectiveTwist.OrientedAnchorFeasibility
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","fn","arg","fn","fn","fn"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.OrientedAnchorFeasibility.ImagProbe

namespace Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.OrientedAnchorFeasibility.RealProbe
open OrientedTriangle
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
universe u

private abbrev Params := Σ F : Type u, Field F
private abbrev sig : Signature where
  Params := Params.{u}
  State F := F.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ F := F.1 → F.1 → F.1 → F.1
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig.{u} :=
  realize sig (fun _ F a => @realCycle F.1 F.2 a) (fun e => nomatch e)
private def rejected : Realization sig.{u} :=
  realize sig (fun _ F _ _ _ _ => (letI := F.2; (0 : F.1))) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig.{u}
  Law V := ∀ {R : Type u} [Field R] (a b x y : R),
    2*V.readout () ⟨R,inferInstance⟩ a b x y =
      a*((b+x)^2+y^2)+b*((a+x)^2+y^2)+
      (a+b+2*x)*(x^2+y^2)-a*b*(a+b+2*x)
private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let F := ULift.{u} ℚ
  have he := h (R := F) 1 1 1 0
  change (2 : F)*0 = 1*((1+1)^2+0^2)+1*((1+1)^2+0^2)+(1+1+2*1)*(1^2+0^2)-1*1*(1+1+2*1) at he
  norm_num at he
  exact (by decide : (0 : ℚ) ≠ 8) (congrArg ULift.down he)
private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro i
  let F := ULift.{u} ℚ
  refine ⟨⟨F,inferInstance⟩, 1, 2, ?_⟩
  intro h
  have he := congrFun (congrFun (congrFun h 1) 1) 0
  change realCycle (1 : F) 1 1 0 = realCycle 2 1 1 0 at he
  norm_num [realCycle] at he
  exact (by decide : (4 : ℚ) ≠ 6) (congrArg ULift.down he)

def family : Registration arena.{u} (type_of% @real_cycle_from_edges.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@real_cycle_from_edges, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@real_cycle_from_edges.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `OrientedTriangle.real_cycle_from_edges.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.OrientedAnchorFeasibility.RealProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ F a => @realCycle F.1 F.2 a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.ProjectiveTwist.OrientedAnchorFeasibility
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","fn","arg","arg","fn","fn","fn"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.OrientedAnchorFeasibility.RealProbe

namespace Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.OrientedAnchorFeasibility.AnchorPosProbe
open OrientedTriangle
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
universe u

private abbrev Params := Σ F : Type u, Field F
private abbrev sig : Signature where
  Params := Params.{u}
  State F := F.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ F := F.1 → F.1 → F.1 → F.1
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig.{u} :=
  realize sig (fun _ F a => @det F.1 F.2 a) (fun e => nomatch e)
private def rejected : Realization sig.{u} :=
  realize sig (fun _ F _ _ _ _ => (letI := F.2; (1 : F.1))) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig.{u}
  Law V := ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b x y p q r s : R) (_ha : 0<a)
    (_hd : 0<V.readout () ⟨R,inferInstance⟩ a b x y)
    (_h : p≠0 ∨ q≠0 ∨ r≠0 ∨ s≠0),
    0 < a*(p^2+q^2)+b*(r^2+s^2)+2*(p*(x*r-y*s)+q*(x*s+y*r))
private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let F := ULift.{u} ℚ
  let : IsStrictOrderedRing F :=
    Function.Injective.isStrictOrderedRing ULift.down rfl rfl
      (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl
  have ha : (0 : F) < 1 := by change (0:ℚ)<1; norm_num
  have hd : (0 : F) < rejected.readout () ⟨F,inferInstance⟩ 1 (-1) 0 0 := by
    change (0: F)<1
    exact ha
  have hn : (1:F) ≠ 0 := by exact one_ne_zero
  have he := h (R := F) 1 (-1) 0 0 0 0 1 0 ha hd (Or.inr (Or.inr (Or.inl hn)))
  change (0:ℚ) < 1*(0^2+0^2)+(-1)*(1^2+0^2)+2*(0*(0*1-0*0)+0*(0*0+0*1)) at he
  norm_num at he
private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro i
  let F := ULift.{u} ℚ
  refine ⟨⟨F,inferInstance⟩, 1, 2, ?_⟩
  intro h
  have he := congrFun (congrFun (congrFun h 1) 0) 0
  change det (1 : F) 1 0 0 = det 2 1 0 0 at he
  norm_num [det] at he
  exact (by decide : (1 : ℚ) ≠ 2) (congrArg ULift.down he)

def family : Registration arena.{u} (type_of% @anchor_positive.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@anchor_positive, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@anchor_positive.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `OrientedTriangle.anchor_positive.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.OrientedAnchorFeasibility.AnchorPosProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ F a => @det F.1 F.2 a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.ProjectiveTwist.OrientedAnchorFeasibility
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","body","domain","arg","fn","fn","fn"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms family
#print axioms registration
end Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.OrientedAnchorFeasibility.AnchorPosProbe
namespace Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.OrientedAnchorFeasibility.FeasibilityDetProbe
open OrientedTriangle
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
universe u

private abbrev F := ULift.{u} ℚ
local instance : IsStrictOrderedRing F.{u} :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl (fun _ _ => rfl)
    (fun _ _ => rfl) Iff.rfl Iff.rfl
private abbrev Params := Σ R : Type u, Field R
private abbrev sig : Signature where
  Params := Params.{u}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1 → p.1 → p.1 → p.1
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig.{u} :=
  realize sig (fun _ p a => @det p.1 p.2 a) (fun e => nomatch e)
private def rejected : Realization sig.{u} :=
  realize sig (fun _ p _ _ _ _ => (letI := p.2; (0 : p.1))) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig.{u}
  Law V := ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b c d r s t u v : R) (_hd : 0<d) (_hr : r=a*b-d)
    (_hu : 2*u=a*s+b*t+c*r-a*b*c),
    let x := (c-a-b)/2
    let y := v/d
    (∃ xy : R × R, Realizes a b c d r s t u v xy.1 xy.2) ↔
      (d=V.readout () ⟨R,inferInstance⟩ a b x y ∧ s=(b+x)^2+y^2 ∧ t=(a+x)^2+y^2)
private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hh := h (R := F.{u}) 1 1 2 1 0 1 1 0 0 (by norm_num) (by norm_num) (by norm_num)
  have he : ∃ xy : F.{u} × F.{u}, Realizes 1 1 2 1 0 1 1 0 0 xy.1 xy.2 := by
    refine ⟨(0,0),?_⟩
    norm_num [Realizes,det,realCycle,imagCycle]
  have hb := (hh.mp he).1
  change (1:F.{u})=0 at hb
  exact one_ne_zero hb
private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro i
  refine ⟨⟨F.{u},inferInstance⟩, 1, 2, ?_⟩
  intro h
  have he := congrFun (congrFun (congrFun h 1) 0) 0
  change det (1:F.{u}) 1 0 0 = det 2 1 0 0 at he
  norm_num [det] at he
def family : Registration arena.{u} (type_of% @anchor_feasibility_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@anchor_feasibility_iff, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@anchor_feasibility_iff.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `OrientedTriangle.anchor_feasibility_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.OrientedAnchorFeasibility.FeasibilityDetProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p a => @det p.1 p.2 a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.ProjectiveTwist.OrientedAnchorFeasibility
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","arg","fn","arg","arg","fn","fn","fn"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms family
#print axioms registration
end Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.OrientedAnchorFeasibility.FeasibilityDetProbe

namespace Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.OrientedAnchorFeasibility.CandidateUniqueControl
open OrientedTriangle
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
universe u

private abbrev Params := Σ F : Type u, Field F
private abbrev sig : Signature where
  Params := Params.{u}
  State F := F.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ F := F.1 → F.1 → F.1 → F.1 → F.1 → F.1 → F.1 → F.1 → F.1 → F.1 → Prop
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig.{u} :=
  realize sig (fun _ F a => @Realizes F.1 F.2 a) (fun e => nomatch e)
private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => True) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig.{u}
  Law V := ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b c d r s t u v x y : R) (_hd : 0<d)
    (_h : V.readout () ⟨R,inferInstance⟩ a b c d r s t u v x y),
    x=(c-a-b)/2 ∧ y=v/d
private instance liftedStrict : IsStrictOrderedRing (ULift.{u} ℚ) :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl
private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let F := ULift.{u} ℚ
  have hp : (0 : F)<1 := by change (0 : ℚ)<1; norm_num
  have he := (h (R := F) 0 0 2 1 0 0 0 0 0 0 0 hp trivial).1
  have hb := congrArg ULift.down he
  change (0 : ℚ) = (2-0-0)/2 at hb
  norm_num at hb
private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro i
  let F := ULift.{u} ℚ
  refine ⟨⟨F,inferInstance⟩, 1, 2, ?_⟩
  intro h
  have he := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
    (congrFun (congrFun (congrFun (congrFun h 1) 2) 1) 0) 1) 1) 0) 0) 0) 0
  change Realizes (1 : F) 1 2 1 0 1 1 0 0 0 0 =
    Realizes (2 : F) 1 2 1 0 1 1 0 0 0 0 at he
  have ht : Realizes (1 : F) 1 2 1 0 1 1 0 0 0 0 := by
    unfold Realizes det realCycle imagCycle
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply ULift.down_injective
    · change (2 : ℚ)=1+1+2*0; norm_num
    · change (1 : ℚ)=1*1-0^2-0^2; norm_num
    · change (0 : ℚ)=0^2+0^2; norm_num
    · change (1 : ℚ)=(1+0)^2+0^2; norm_num
    · change (1 : ℚ)=(1+0)^2+0^2; norm_num
    · change (0 : ℚ)=0*(1+0)*(1+0)+0^2*(1+1+0); norm_num
    · change (0 : ℚ)=0*((1+0)*(1+0)-0^2)-0*0*(1+1+2*0); norm_num
  have hh := (Eq.mp he ht).1
  have hb := congrArg ULift.down hh
  change (2 : ℚ)=2+1+2*0 at hb
  norm_num at hb

def family : Registration arena.{u} (type_of% @anchor_candidate_unique.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@anchor_candidate_unique, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@anchor_candidate_unique.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `OrientedTriangle.anchor_candidate_unique.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.OrientedAnchorFeasibility.CandidateUniqueControl.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ F a => @Realizes F.1 F.2 a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.ProjectiveTwist.OrientedAnchorFeasibility
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","domain","fn","fn","fn","fn","fn","fn","fn","fn","fn","fn"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms family
#print axioms registration
end Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.OrientedAnchorFeasibility.CandidateUniqueControl

