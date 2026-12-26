import D5.S3.Arith.CyclotomicFields.GoldenCyclotomicDescent
import Reg.Support.UniverseSingleReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum

noncomputable section
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Arith.CyclotomicFields.GoldenCyclotomicDescent
namespace Reg.D5.S3.Arith.CyclotomicFields.GoldenCyclotomicDescent
universe u

private abbrev Params := Σ A : Type u, Σ inst : CommGroup A,
  Σ _ : (letI := inst; A ≃* A), ℕ
private abbrev sig : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params (fun p => p.1) (fun p => p.1)
private def actual : Realization sig.{u} :=
  realize sig (fun _ p x => letI := p.2.1; (p.2.2.1^[p.2.2.2]) x/x) (fun e => nomatch e)
private def rejected : Realization sig.{u} :=
  realize sig (fun _ p _ => letI := p.2.1; 1) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig.{u}
  Law V := ∀ {A : Type u} [inst : CommGroup A] (σ : A ≃* A) (n : ℕ) (x : A),
    cyclicNorm σ n (σ x/x) = V.readout () ⟨A,inst,σ,n⟩ x
private def invAuto (A : Type u) [CommGroup A] : A ≃* A :=
  { toEquiv := Equiv.inv A
    map_mul' := fun x y => by simp [mul_comm] }
private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let A := ULift.{u} (Multiplicative ℤ)
  let x : A := ⟨Multiplicative.ofAdd 1⟩
  have hc := h (invAuto A) 1 x
  change cyclicNorm (invAuto A) 1 ((invAuto A) x/x) = 1 at hc
  have hh := cyclicNorm_ratio (invAuto A) 1 x
  rw [hh] at hc
  have hh' := congrArg (fun y : A => y.down.toAdd) hc
  change (-1:ℤ)-1=0 at hh'
  norm_num at hh'
private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro i
  cases i
  let A := ULift.{u} (Multiplicative ℤ)
  let x : A := ⟨Multiplicative.ofAdd 1⟩
  refine ⟨⟨A,inferInstance,invAuto A,1⟩,1,x,?_⟩
  change (invAuto A) 1/1 ≠ (invAuto A) x/x
  intro h
  have hh := congrArg (fun y : A => y.down.toAdd) h
  change (0:ℤ)=(-1)-1 at hh
  norm_num at hh
def family : Registration arena.{u} (type_of% @cyclicNorm_ratio.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cyclicNorm_ratio.{u},rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@cyclicNorm_ratio.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `D5.S3.Arith.CyclotomicFields.GoldenCyclotomicDescent.cyclicNorm_ratio.__information_unit
  realizationName := `Reg.D5.S3.Arith.CyclotomicFields.GoldenCyclotomicDescent.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p x => letI := p.2.1; (p.2.2.1^[p.2.2.2]) x/x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CyclotomicFields.GoldenCyclotomicDescent
    definition := none
    coordinates := #[0,1,2,3]
    readouts := #[{
      path := #["body","body","body","body","body","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Arith.CyclotomicFields.GoldenCyclotomicDescent
end
