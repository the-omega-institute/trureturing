import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Separation.BooleanBlockClassInclusion
import Reg.Support.DependentFamily

/-! The candidate blocking's realization predicate over the full function space. -/

namespace Reg.D5.S3.Observer.Separation.BooleanBlockClassInclusion

open _root_.D5.S3.Observer.Separation.BooleanBlockClassInclusion
open _root_.D5.S3.Observer.Separation.FixedBlockBoolean (evaluate)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe uP uI uJ uY

noncomputable section

set_option linter.checkUnivs false in
private abbrev Parameters :=
  Σ P : Type uP, Σ J : Type uJ, Σ _ : Type uY, P → J

set_option linter.checkUnivs false in
private abbrev signature : Signature where
  Params := Parameters.{uP,uJ,uY}
  State p := (p.1 → Bool) → p.2.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

private def recognizes (p : Parameters.{uP,uJ,uY}) (F : signature.State p) : Bool := by
  classical
  exact decide (Realizes p.2.2.2 F)

private def actual : Realization signature.{uP,uJ,uY} :=
  realize signature (fun _ p F => recognizes p F) (fun e => nomatch e)

private def rejected : Realization signature.{uP,uJ,uY} :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

set_option linter.checkUnivs false in
private def arena : Arena where
  signature := signature.{uP,uJ,uY}
  Law R := ∀ {P : Type uP} {I : Type uI} {J : Type uJ} {Y : Type uY}
    (w : P → I) (v : P → J) (y₀ y₁ y₂ : Y)
    (_h01 : y₀ ≠ y₁) (_h02 : y₀ ≠ y₂) (_h12 : y₁ ≠ y₂),
    (∀ F : (P → Bool) → Y, Realizes w F → R.readout () ⟨P, J, Y, v⟩ F = true) ↔
      SingletonRefinement w v

private theorem constant_realizes {P I Y : Type*} (w : P → I) (value : Y) :
    Realizes w (fun _ => value) :=
  ⟨fun _ _ => false, fun _ => value, fun _ => rfl⟩

private theorem rejected_law : ¬ arena.{uP,uI,uJ,uY}.Law rejected := by
  intro law
  let w : ULift.{uP} Bool → ULift.{uI} Unit := fun _ => ⟨()⟩
  let v : ULift.{uP} Bool → ULift.{uJ} Unit := fun _ => ⟨()⟩
  let y₀ : ULift.{uY} (Fin 3) := ⟨0⟩
  let y₁ : ULift.{uY} (Fin 3) := ⟨1⟩
  let y₂ : ULift.{uY} (Fin 3) := ⟨2⟩
  have distinct₀₁ : y₀ ≠ y₁ := fun h => (by decide : (0 : Fin 3) ≠ 1) (congrArg ULift.down h)
  have distinct₀₂ : y₀ ≠ y₂ := fun h => (by decide : (0 : Fin 3) ≠ 2) (congrArg ULift.down h)
  have distinct₁₂ : y₁ ≠ y₂ := fun h => (by decide : (1 : Fin 3) ≠ 2) (congrArg ULift.down h)
  have h : SingletonRefinement w v := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ n => (n rfl).elim⟩
  have bad := ((law w v y₀ y₁ y₂ distinct₀₁ distinct₀₂ distinct₁₂).mpr h)
    (fun _ => y₀) (constant_realizes w y₀)
  cases bad

def family : Registration arena.{uP,uI,uJ,uY} (type_of% (@inclusion_iff.{uP,uI,uJ,uY})) where
  actual := actual
  bridge := by simp only [arena, actual, realize, recognizes, decide_eq_true_eq]
  variation := ⟨by simpa only [arena, actual, realize, recognizes, decide_eq_true_eq] using
    (@inclusion_iff.{uP,uI,uJ,uY}), rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j diff
      exact (diff (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    classical
    intro i
    let w : ULift.{uP} Bool → Bool := ULift.down
    let v : ULift.{uP} Bool → ULift.{uJ} Unit := fun _ => ⟨()⟩
    let y₀ : ULift.{uY} (Fin 3) := ⟨0⟩
    let y₁ : ULift.{uY} (Fin 3) := ⟨1⟩
    let y₂ : ULift.{uY} (Fin 3) := ⟨2⟩
    have distinct₀₁ : y₀ ≠ y₁ := fun h => (by decide : (0 : Fin 3) ≠ 1) (congrArg ULift.down h)
    have distinct₀₂ : y₀ ≠ y₂ := fun h => (by decide : (0 : Fin 3) ≠ 2) (congrArg ULift.down h)
    have distinct₁₂ : y₁ ≠ y₂ := fun h => (by decide : (1 : Fin 3) ≠ 2) (congrArg ULift.down h)
    have n : ¬ SingletonRefinement w v := by
      intro h
      have refineKernel := h.1
      exact Bool.false_ne_true (refineKernel (a := ⟨false⟩) (b := ⟨true⟩) rfl)
    have failInclusion := mt (inclusion_iff w v y₀ y₁ y₂ distinct₀₁ distinct₀₂ distinct₁₂).mp n
    push Not at failInclusion
    obtain ⟨F, _, hF⟩ := failInclusion
    refine ⟨⟨ULift.{uP} Bool, ULift.{uJ} Unit, ULift.{uY} (Fin 3), v⟩, fun _ => y₀, F, ?_⟩
    simp [actual, realize, recognizes, constant_realizes v y₀, hF]
    exact Bool.noConfusion

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
    (@inclusion_iff.{uP,uI,uJ,uY}) (Realization signature.{uP,uJ,uY}) Unit Unit where
  unitName := `Reg.D5.S3.Observer.Separation.BooleanBlockClassInclusion.inclusion
  realizationName := `Reg.D5.S3.Observer.Separation.BooleanBlockClassInclusion.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p F => recognizes p F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.BooleanBlockClassInclusion
    definition := none
    coordinates := #[0, 2, 3, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[
    { name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `pp.unicode.fun, value := .bool true },
    { name := `relaxedAutoImplicit, value := .bool false }]

#print axioms registration

end

end Reg.D5.S3.Observer.Separation.BooleanBlockClassInclusion
