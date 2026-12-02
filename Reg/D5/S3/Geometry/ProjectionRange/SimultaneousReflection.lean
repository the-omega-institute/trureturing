import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.ProjectionRange.SimultaneousReflection
import Reg.Support.SingleDependentReadout
import Reg.Support.RealScalarLift

noncomputable section
set_option autoImplicit false
universe k e i
namespace Reg.D5.S3.Geometry.ProjectionRange.SimultaneousReflection

open _root_.D5.S3.Geometry.ProjectionRange.SimultaneousReflection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open Submodule
open scoped InnerProductSpace

set_option linter.checkUnivs false in
abbrev Params := Σ K : Type k, Σ _ : RCLike K, Σ E : Type e, Σ _ : NormedAddCommGroup E,
  Σ _ : InnerProductSpace K E, Σ _ : Type i, E

abbrev Data (p : Params.{k,e,i}) := p.2.2.2.2.2.1 → p.2.2.1

def castFamily (p : Params.{k,e,i}) (x : Data p) : Data p :=
  letI := p.2.1
  letI := p.2.2.2.1
  letI := p.2.2.2.2.1
  reflected p.1 p.2.2.2.2.2.2 x

set_option linter.checkUnivs false in
abbrev sig : Signature where
  Params := Params.{k,e,i}
  State := Data
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := Data
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization sig.{k,e,i} :=
  realize sig (fun _ p x => castFamily p x) (fun e => nomatch e)

def erased : Realization sig.{k,e,i} :=
  realize sig (fun _ p _ => letI := p.2.2.2.1; fun _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
abbrev arena : Arena where
  signature := sig.{k,e,i}
  Law R := ∀ {𝕜 : Type k} [RCLike 𝕜] {E : Type e} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {ι : Type i} (n : E) (x y : ι → E),
    (R.readout () ⟨𝕜,inferInstance,E,inferInstance,inferInstance,ι,n⟩ x = y ↔ displacements 𝕜 x y ≤ 𝕜 ∙ n ∧ 𝕜 ∙ n ≤ admissible 𝕜 x y) ∧
    ((∃ m : E, reflected 𝕜 m x=y) ↔
      (∃ m : E, displacements 𝕜 x y ≤ 𝕜 ∙ m) ∧ displacements 𝕜 x y ≤ admissible 𝕜 x y) ∧
    (∀ j, x j ≠ y j → (∃ m : E, reflected 𝕜 m x=y) →
      reflected 𝕜 (x j-y j) x=y ∧
        (∀ m : E, reflected 𝕜 m x=y ↔ (𝕜 ∙ m) = 𝕜 ∙ (x j-y j))) ∧
    (x=y → (reflected 𝕜 n x=y ↔ n ∈ admissible 𝕜 x y))

private abbrev K := ULift.{k} ℝ
private abbrev E := ULift.{e} ℝ
private abbrev I := ULift.{i} Unit
private def one : I.{i} → E.{e} := fun _ => ULift.up 1

private theorem identity (v : E.{e}) : (K.{k} ∙ (0:E.{e}))ᗮ.reflection v = v := by
  apply (Submodule.reflection_eq_self_iff _).mpr
  simp [Submodule.span_zero_singleton]

private theorem erased_fails : ¬arena.{k,e,i}.Law erased := by
  intro h
  have known := (simultaneous_reflection (𝕜:=K.{k}) (0:E.{e}) one.{e,i} one).1
  have real : reflected K.{k} (0:E.{e}) one.{e,i} = one := funext fun _ => identity _
  have bad := (h (𝕜:=K.{k}) (0:E.{e}) one.{e,i} one).1.mpr (known.mp real)
  have atUnit := congrFun bad (ULift.up ())
  change (0:E.{e}) = ULift.up 1 at atUnit
  exact zero_ne_one (congrArg ULift.down atUnit)

private theorem dependence : ObservationalDependence sig.{k,e,i} actual := by
  intro _
  let p : Params.{k,e,i} := ⟨K.{k},inferInstance,E.{e},inferInstance,inferInstance,I.{i},0⟩
  refine ⟨p,(fun _ => 0),one.{e,i},?_⟩
  intro h
  have eq := congrFun h (ULift.up ())
  change (K.{k} ∙ (0:E.{e}))ᗮ.reflection 0 = (K.{k} ∙ (0:E.{e}))ᗮ.reflection (ULift.up 1) at eq
  rw [identity,identity] at eq
  exact zero_ne_one (congrArg ULift.down eq)

def evidence : Registration arena.{k,e,i} (type_of% (@simultaneous_reflection.{k,e,i})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@simultaneous_reflection.{k,e,i},erased,erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased,?_,rfl,erased_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def familyRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@simultaneous_reflection.{k,e,i}) (Realization sig.{k,e,i}) Unit Unit where
  unitName := `D5.S3.Geometry.ProjectionRange.SimultaneousReflection.simultaneous_reflection.audit
  realizationName := `Reg.D5.S3.Geometry.ProjectionRange.SimultaneousReflection.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{k,e,i}⟩
  objectArena := .source ⟨arena.{k,e,i}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{k,e,i} ⟨evidence.{k,e,i}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{k,e,i} (fun _ p v => castFamily p v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProjectionRange.SimultaneousReflection
    definition := none
    coordinates := #[0,2,5,6]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","fn","arg","fn","arg","fn","arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms familyRegistration

end Reg.D5.S3.Geometry.ProjectionRange.SimultaneousReflection
