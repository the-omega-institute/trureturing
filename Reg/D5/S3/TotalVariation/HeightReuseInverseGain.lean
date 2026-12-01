import LeanInformationAuditInterface.Contract.Registration
import D5.S3.TotalVariation.HeightReuseInverseGain
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.TotalVariation.HeightReuseInverseGain
open _root_.D5.S3.TotalVariation.HeightReuseInverseGain
open _root_.D5.S3.TotalVariation.Pinsker
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
universe u v

abbrev sig : Signature where
  Params := Type u
  State p := p → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization sig.{u} := realize sig (fun _ _ e => e) (fun x => nomatch x)
def vanished : Realization sig.{u} := realize sig (fun _ _ _ _ => 0) (fun x => nomatch x)

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨ULift.{u} Unit,fun _ => 0, fun _ => 2,?_⟩
  intro h
  have := congrFun h (ULift.up ())
  norm_num [actual,realize] at this

abbrev columnArena : Arena where
  signature := sig.{u}
  Law R := ∀ {I : Type u} {J : Type v} [Fintype I] [Fintype J]
    (L : J → I → ℝ) {C : ℝ} (_ : 0 ≤ C),
    (∀ e : I → ℝ, (∑ i, e i) = 0 →
      totalVariation (decode L e) 0 ≤ C * errorSize (R.readout () I e)) ↔
      ∀ a b : I, totalVariation (fun j => L j a) (fun j => L j b) ≤ C

private theorem columnVanished : ¬ columnArena.{u,v}.Law vanished := by
  intro h
  let L (_ : ULift.{v} Unit) (i : ULift.{u} Bool) : ℝ := if i.down then 1 else 0
  let e (i : ULift.{u} Bool) : ℝ := if i.down then 1 else -1
  have branch : ∀ a b : ULift.{u} Bool,
      totalVariation (fun j => L j a) (fun j => L j b) ≤ 1 := by
    rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> norm_num [L,totalVariation]
  have r := (h L (C := 1) (by norm_num)).mpr branch e (by
    rw [←Equiv.ulift.symm.sum_comp]; norm_num [e,Fintype.sum_bool])
  change totalVariation (decode L e) 0 ≤ 1 * errorSize (fun _ => 0) at r
  norm_num [errorSize,totalVariation,decode,L,e,←Equiv.ulift.symm.sum_comp,Fintype.sum_bool] at r

abbrev tensorSig : Signature where
  Params := ℕ
  State n := (Fin (n+1) → Bool) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ n := (Fin (n+1) → Bool) → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def tensorActual : Realization tensorSig := realize tensorSig (fun _ _ e => e) (fun x => nomatch x)
def tensorVanishedRead : Realization tensorSig := realize tensorSig (fun _ _ _ _ => 0) (fun x => nomatch x)

private theorem tensorDependence : ObservationalDependence tensorSig tensorActual := by
  intro _
  refine ⟨0,fun _ => 0,fun _ => 2,?_⟩
  intro h
  have := congrFun h (fun _ => false)
  norm_num [tensorActual,realize] at this

abbrev tensorArena : Arena where
  signature := tensorSig
  Law R := ∀ (n : ℕ) (C : ℝ) (_ : 0 ≤ C),
    (∀ e : (Fin (n+1) → Bool) → ℝ, (∑ i, e i) = 0 →
      totalVariation (decode tensorInverse e) 0 ≤
        C * errorSize (R.readout () n e)) ↔ 4*5^n ≤ C

private theorem tensorVanished : ¬ tensorArena.Law tensorVanishedRead := by
  intro h
  have test := (h 0 4 (by norm_num)).mpr (by norm_num)
  have bogus : ∀ e : (Fin 1 → Bool) → ℝ, (∑ i,e i)=0 →
        totalVariation (decode tensorInverse e) 0 ≤ 0 * errorSize e := by
    intro e he
    simpa [tensorVanishedRead,realize,errorSize,totalVariation] using test e he
  have no := (height_reuse_tensor_gain 0 0 le_rfl).mp bogus
  norm_num at no

def evidenceColumn : Registration columnArena.{u,v} (type_of% (@signed_gain_iff_columns.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signed_gain_iff_columns.{u,v},vanished,columnVanished⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨vanished,?_,rfl,columnVanished⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registrationColumn : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_gain_iff_columns.{u,v}) (Realization sig.{u}) Unit Unit where
  unitName := `D5.S3.TotalVariation.HeightReuseInverseGain.signed_gain_iff_columns.audit
  realizationName := `Reg.D5.S3.TotalVariation.HeightReuseInverseGain.evidenceColumn
  realizationSource := none
  generated := false
  arena := .source ⟨columnArena.{u,v}⟩
  objectArena := .source ⟨columnArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source columnArena.{u,v} ⟨evidenceColumn⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.TotalVariation.HeightReuseInverseGain
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","fn","arg","body","body","arg","arg","arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


def evidenceTensor : Registration tensorArena (type_of% (@height_reuse_tensor_gain)) where
  actual := tensorActual
  bridge := Iff.rfl
  variation := ⟨@height_reuse_tensor_gain,tensorVanishedRead,tensorVanished⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨tensorVanishedRead,?_,rfl,tensorVanished⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := tensorDependence

def registrationTensor : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@height_reuse_tensor_gain) (Realization tensorSig) Unit Unit where
  unitName := `D5.S3.TotalVariation.HeightReuseInverseGain.height_reuse_tensor_gain.audit
  realizationName := `Reg.D5.S3.TotalVariation.HeightReuseInverseGain.evidenceTensor
  realizationSource := none
  generated := false
  arena := .source ⟨tensorArena⟩
  objectArena := .source ⟨tensorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source tensorArena ⟨evidenceTensor⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tensorSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.TotalVariation.HeightReuseInverseGain
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","fn","arg","body","body","arg","arg","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Reg.D5.S3.TotalVariation.HeightReuseInverseGain
