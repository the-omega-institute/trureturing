import D5.S3.Geometry.Hyperideal.ProjectiveVolume.FiniteCoverLocality
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.FiniteCoverLocality.ResidualBound
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.FiniteCoverLocality
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators
universe u
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℕ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ p n => p.1^n * (p.2 / (1-p.1))) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ {E : Type u} [Fintype E] [DecidableEq E] [Nonempty E]
    (R:E→E→Prop) (S:Set E) (K:E→E→ℝ) (x b:E→ℝ) (q B:ℝ)
    (hq:0≤q) (hq1:q<1) (hB:0≤B)
    (hrow:∀ i, (∑ j, |K i j|)≤q) (hb:∀ i, |b i|≤B)
    (sparse:∀ i j, ¬ R i j → K i j=0) (source:∀ i, i∉S → b i=0)
    (equation:∀ i, x i=b i+act K x i) (n:Nat) (i:E) (h:away R S n i),
    |x i|≤V.readout () ⟨q,B⟩ n
private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hc := @h (ULift.{u} Unit) inferInstance inferInstance inferInstance
    (fun _ _ => True) Set.univ (fun _ _ => 0) (fun _ => 1) (fun _ => 1)
    0 1 (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by simp) (by simp) (by simp) (by simp [act])
    0 ⟨()⟩ trivial
  change |(1:ℝ)| ≤ 0 at hc
  norm_num at hc
private theorem actual_dependence : actual.readout () ⟨1/2,1⟩ 0 ≠ actual.readout () ⟨1/2,1⟩ 1 := by
  change (1/2:ℝ)^0*(1/(1-1/2)) ≠ (1/2:ℝ)^1*(1/(1-1/2))
  norm_num
def family : Registration arena.{u} (type_of% @residual_locality_bound.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@residual_locality_bound.{u},rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.{u}.Law actual rejected rejected_law
  dependence := fun _ => ⟨⟨1/2,1⟩,0,1,actual_dependence⟩
#print axioms family
def registration :
    Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
      (@residual_locality_bound.{u}) (Realization sig) Unit Unit where
  unitName := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.FiniteCoverLocality.residual_locality_bound.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.FiniteCoverLocality.ResidualBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.FiniteCoverLocality
    definition := none
    coordinates := #[9,10]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","arg"]
      stateBinder := 19
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms registration

end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.FiniteCoverLocality.ResidualBound
