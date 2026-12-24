import D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual.ZeroCoinProbe
open _root_.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ _ m => 128*m-158) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (m : ℝ) (_hm : 3≤m),
    1 - m*(m-1)*(V.readout () () m)/(128*m*(m-1)*(m+2)) = 207/(64*(m+2))
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h 3 (by norm_num)
  norm_num [rejected,realize] at he
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(),3,4,?_⟩
  change (128*3-158 : ℝ) ≠ 128*4-158
  norm_num

def family : Registration arena (type_of% @zero_coin_error) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨zero_coin_error,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@zero_coin_error) (Realization sig) Unit Unit where
  unitName := `D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual.zero_coin_error.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual.ZeroCoinProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ m => 128*m-158) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","fn","arg","arg","fn","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual.ZeroCoinProbe

namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual.MarginProbe
open _root_.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ _ m => 128*m*(m-1)*(m+2)) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (m : ℝ) (_hm : 3≤m),
    let Z := V.readout () () m
    let a := 576*(m-1)/Z
    let b := 324/Z
    b^2/(a+2*b) = 729/(64*m*(m-1)*(m+2)*(8*m+1))
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h 3 (by norm_num)
  norm_num [rejected,realize] at he
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(),3,4,?_⟩
  change (128*3*(3-1)*(3+2) : ℝ) ≠ 128*4*(4-1)*(4+2)
  norm_num

def family : Registration arena (type_of% @original_cap_margin_exact) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨original_cap_margin_exact,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@original_cap_margin_exact) (Realization sig) Unit Unit where
  unitName := `D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual.original_cap_margin_exact.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual.MarginProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ m => 128*m*(m-1)*(m+2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual.MarginProbe

namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual.SharpThirdProbe
open _root_.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual
open _root_.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSeparation (moment)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ b a => b^2/a) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => -1) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (a b : ℝ) (_ha : 0<a) (_hb : a^2≤b) (_hle : b≤a),
    ∃ w x : Fin 2 → ℝ, (∀ i, 0≤w i) ∧ (∀ i, 0≤x i ∧ x i≤1) ∧
       (∑ i, w i)=1 ∧ moment w x 1=a ∧ moment w x 2=b ∧ moment w x 3=V.readout () b a
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨w,x,hw,hx,_,_,_,he⟩ := h 1 1 (by norm_num) (by norm_num) (by norm_num)
  change moment w x 3 = -1 at he
  have hm : 0 ≤ moment w x 3 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i) (pow_nonneg (hx i).1 _)
  linarith
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨1,1,2,?_⟩
  change ((1:ℝ)^2/1) ≠ (1^2/2)
  norm_num

def family : Registration arena (type_of% @two_point_attains) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨two_point_attains,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@two_point_attains) (Realization sig) Unit Unit where
  unitName := `D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual.two_point_attains.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual.SharpThirdProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ b a => b^2/a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body","body","body","body","body","arg","body","arg","body","arg","arg","arg","arg","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual.SharpThirdProbe

namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual.CubicSeparatorProbe
open _root_.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual
open _root_.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSeparation (moment)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators
universe u
private abbrev Params := Σ ι : Type u, Σ _ : Fintype ι, Σ _ : ι → ℝ, ι → ℝ
private abbrev sig : Signature where
  Params := Params.{u}
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig.{u} :=
  realize sig (fun _ p k => @moment p.1 p.2.1 p.2.2.1 p.2.2.2 k) (fun e => nomatch e)
private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig.{u}
  Law V := ∀ {ι : Type u} [Fintype ι] (w x : ι → ℝ)
    (_hw : ∀ i, 0≤w i) (_hx : ∀ i, 0≤x i) (l : ℝ),
    0≤ V.readout () ⟨ι,inferInstance,w,x⟩ 3 - 2*l*moment w x 2 + l^2*moment w x 1
private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let I := ULift.{u} (Fin 1)
  have he := h (ι := I) (fun _ => 1) (fun _ => 1)
    (fun _ => by norm_num) (fun _ => by norm_num) 1
  have hc : Fintype.card I = 1 := by simp [I]
  norm_num [rejected,realize,moment,hc] at he
private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro i
  let I := ULift.{u} (Fin 1)
  refine ⟨⟨I,inferInstance,fun _ => 1,fun _ => 2⟩,1,2,?_⟩
  change moment (fun _ : I => 1) (fun _ => 2) 1 ≠ moment (fun _ : I => 1) (fun _ => 2) 2
  have hc : Fintype.card I = 1 := by simp [I]
  norm_num [moment,hc]

def family : Registration arena.{u} (type_of% @separator.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@separator,rejected,rejected_law⟩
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
      (@separator.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual.separator.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual.CubicSeparatorProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p k => @moment p.1 p.2.1 p.2.2.1 p.2.2.2 k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual
    definition := none
    coordinates := #[0,2,3]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","arg","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual.CubicSeparatorProbe

namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual.ThirdLowerProbe
open _root_.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual
open _root_.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSeparation (moment)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators
universe u
private abbrev Params := Σ ι : Type u, Σ _ : Fintype ι, Σ _ : ι → ℝ, ι → ℝ
private abbrev sig : Signature where
  Params := Params.{u}
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig.{u} :=
  realize sig (fun _ p k => @moment p.1 p.2.1 p.2.2.1 p.2.2.2 k) (fun e => nomatch e)
private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig.{u}
  Law V := ∀ {ι : Type u} [Fintype ι] (w x : ι → ℝ)
    (_hw : ∀ i, 0≤w i) (_hx : ∀ i, 0≤x i)
    (_ha : 0<moment w x 1),
    (moment w x 2)^2 / moment w x 1 ≤ V.readout () ⟨ι,inferInstance,w,x⟩ 3
private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let I := ULift.{u} (Fin 1)
  have hc : Fintype.card I = 1 := by simp [I]
  have hm : 0 < moment (fun _ : I => 1) (fun _ => 1) 1 := by norm_num [moment,hc]
  have he := h (ι := I) (fun _ => 1) (fun _ => 1)
    (fun _ => by norm_num) (fun _ => by norm_num) hm
  norm_num [rejected,realize,moment,hc] at he
private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro i
  let I := ULift.{u} (Fin 1)
  refine ⟨⟨I,inferInstance,fun _ => 1,fun _ => 2⟩,1,2,?_⟩
  change moment (fun _ : I => 1) (fun _ => 2) 1 ≠ moment (fun _ : I => 1) (fun _ => 2) 2
  have hc : Fintype.card I = 1 := by simp [I]
  norm_num [moment,hc]

def family : Registration arena.{u} (type_of% @third_lower_bound.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@third_lower_bound,rejected,rejected_law⟩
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
      (@third_lower_bound.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual.third_lower_bound.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual.ThirdLowerProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p k => @moment p.1 p.2.1 p.2.2.1 p.2.2.2 k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual
    definition := none
    coordinates := #[0,2,3]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual.ThirdLowerProbe
