import D5.S0.Computability.HalfDuplex.TwoRounds
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Reg.D5.S0.Computability.HalfDuplex.TwoRounds

open _root_.D5.S0.Computability.HalfDuplex
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

/- The state is the observed function at a fixed triple of types. -/
private abbrev Parameters : Type 1 :=
  Σ _ : Type, Σ _ : Type, Type

/-- The observed state is the source function with its dependent type. -/
private abbrev FunctionState (p : Parameters) : Type :=
  p.1 → p.2.1 → p.2.2

private abbrev signature : Signature.{1, 0, 0, 0, 0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Parameters FunctionState FunctionState

private def actual : Realization signature :=
  realize signature
    (fun (_role : Unit) (p : Parameters) (f : FunctionState p) => f)
    (fun e => nomatch e)

private def erased : Realization signature := by
  classical
  exact realize signature
    (fun (_role : Unit) (p : Parameters) (f : FunctionState p) =>
      if hz : Nonempty p.2.2 then
        fun (_x : p.1) (_y : p.2.1) => Classical.choice hz
      else
        f)
    (fun e => nomatch e)

private def xorFunction (x y : Bool) : Bool :=
  x ^^ y

private theorem constant_silent {X Y Z : Type}
    (x₀ : X) (y₀ : Y) (z : Z) :
    SilentRuns (fun (_x : X) (_y : Y) => z) := by
  apply silent_runs_iff.mpr
  exact ⟨Or.inl (fun (_x : X) (_y₁ _y₂ : Y) => rfl),
    z, z, z, ⟨x₀, y₀, rfl⟩,
    fun (_x : X) (_y : Y) => Or.inl rfl⟩

private theorem erased_xor_silent :
    SilentRuns (erased.readout () ⟨Bool, Bool, Bool⟩ xorFunction) := by
  classical
  have hz : Nonempty Bool := ⟨false⟩
  change SilentRuns
    (if hz : Nonempty Bool then
      fun (_x _y : Bool) => Classical.choice hz
    else
      xorFunction)
  rw [dite_eq_left hz]
  exact constant_silent false false (Classical.choice hz)

/-- Both states use the same fixed parameter triple. -/
private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨Bool, Bool, Bool⟩, xorFunction,
    (fun (_x _y : Bool) => false), ?_⟩
  change xorFunction ≠ (fun (_x _y : Bool) => false)
  intro heq
  have hbad : true = false :=
    congrFun (congrFun heq true) false
  cases hbad

/-- Only the selected function occurrence in `SilentRuns` is replaced. -/
private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {X Y Z : Type} {f : X → Y → Z},
      SilentRuns (R.readout () ⟨X, Y, Z⟩ f) ↔
        (Rows f ∨ Rows (fun (y : Y) (x : X) => f x y)) ∧
          SmallRange f

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  rcases ((law (f := xorFunction)).mp erased_xor_silent).1 with hr | hc
  · have hbad : false = true := hr false false true
    cases hbad
  · have hbad : false = true := hc false false true
    cases hbad

/-- Identity observation gives precisely the original quantified proposition. -/
def sourceRegistration :
    Registration arena (type_of% @silent_runs_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@silent_runs_iff, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@silent_runs_iff) (Realization signature) Unit Unit where
  unitName := .str ``silent_runs_iff "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun (_role : Unit) (p : Parameters) (f : FunctionState p) => f)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.HalfDuplex.TwoRounds
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.Computability.HalfDuplex.TwoRounds
