import D5.S3.Observer.Separation.ModeDependentPermutationRecovery
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.ConceptDynamics.InformationEscape.DependentFamily
import Mathlib.Order.ULift

namespace Reg.D5.S3.Observer.Separation.ModeDependentPermutationRecovery

open _root_.D5.S3.Observer.Separation.ModeDependentPermutationRecovery
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Function

universe u v w

set_option linter.checkUnivs false in
abbrev Params :=
  Sigma fun I : Type u => Sigma fun L : Type v => Sigma fun R : Type w =>
  Sigma fun _ : I => Sigma fun _ : I → I → L => I → I → R

private abbrev Params.I (p : Params.{u,v,w}) := p.1
private abbrev Params.L (p : Params.{u,v,w}) := p.2.1
private abbrev Params.R (p : Params.{u,v,w}) := p.2.2.1
private abbrev Params.x (p : Params.{u,v,w}) := p.2.2.2.1
private abbrev Params.a (p : Params.{u,v,w}) := p.2.2.2.2.1
private abbrev Params.b (p : Params.{u,v,w}) := p.2.2.2.2.2

set_option linter.checkUnivs false in
abbrev signature : Signature where
  Params := Params.{u,v,w}
  State p := Equiv.Perm p.I × Equiv.Perm p.I
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := (p.I → p.L) × (p.I → p.R)
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def actual : Realization signature.{u,v,w} :=
  realize signature (fun _ p s => readout p.a p.b p.x s) (fun e => nomatch e)

noncomputable def rejected : Realization signature.{u,v,w} :=
  realize signature (fun _ p _ => readout p.a p.b p.x (Equiv.refl _, Equiv.refl _))
    (fun e => nomatch e)

set_option linter.checkUnivs false in
def arena : Arena where
  signature := signature.{u,v,w}
  Law z := ∀ {I : Type u} {L : Type v} {R : Type w}
    [Finite I] [LinearOrder L] [LinearOrder R]
    (x : I) (a : I → I → L) (b : I → I → R)
    (_ha : SameWeakOrder a) (_hb : SameWeakOrder b),
    (∃ decode : ((I → L) × (I → R)) → I, ∀ s : Equiv.Perm I × Equiv.Perm I,
      decode (z.readout () ⟨I, L, R, x, a, b⟩ s) = s.2 (s.1 x)) ↔
    (∀ m, Injective (b m)) ∧
      ((∀ i, a x i = a x x → i = x) ∨ Injective (fun m => (a m, b m)))

private theorem rejected_law : ¬ arena.{u,v,w}.Law rejected := by
  classical
  intro law
  let x : ULift.{u} Bool := ⟨false⟩
  let y : ULift.{u} Bool := ⟨true⟩
  let a : ULift.{u} Bool → ULift.{u} Bool → ULift.{v} Bool := fun _ i => ⟨i.down⟩
  let b : ULift.{u} Bool → ULift.{u} Bool → ULift.{w} Bool := fun _ i => ⟨i.down⟩
  have injA : ∀ m, Injective (a m) := fun _ _ _ h => ULift.ext (congrArg (fun z : ULift.{v} Bool => z.down) h)
  have injB : ∀ m, Injective (b m) := fun _ _ _ h => ULift.ext (congrArg (fun z : ULift.{w} Bool => z.down) h)
  obtain ⟨decode, hd⟩ := (law x a b (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)).mpr
    ⟨injB, Or.inl (fun _ h => injA x h)⟩
  have hx := hd (Equiv.refl _, Equiv.refl _)
  have hy := hd (Equiv.refl _, Equiv.swap x y)
  simp only [rejected, realize, Equiv.refl_apply, Equiv.swap_apply_left] at hx hy
  have h : x = y := hx.symm.trans hy
  exact Bool.false_ne_true (congrArg ULift.down h)

noncomputable def staging : Registration arena.{u,v,w} (type_of% (@recovery_iff.{u,v,w})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨recovery_iff, rejected, rejected_law⟩
  sensitivity := ⟨fun role => ⟨rejected, fun j h => False.elim (h (show (j : Unit) = (role : Unit) from @Subsingleton.elim Unit inferInstance j role)),
    rfl, rejected_law⟩, fun i => nomatch i⟩
  dependence := by
    intro role
    let x : ULift.{u} Bool := ⟨false⟩
    let y : ULift.{u} Bool := ⟨true⟩
    let a : ULift.{u} Bool → ULift.{u} Bool → ULift.{v} Bool := fun _ i => ⟨i.down⟩
    let b : ULift.{u} Bool → ULift.{u} Bool → ULift.{w} Bool := fun _ i => ⟨i.down⟩
    classical
    refine ⟨⟨_, _, _, x, a, b⟩, (Equiv.refl _,Equiv.refl _), (Equiv.refl _,Equiv.swap x y), ?_⟩
    intro h
    have hxy : b x x = b x y := by
      simpa [actual, realize, readout] using congrFun (congrArg Prod.snd h) x
    exact Bool.false_ne_true (congrArg ULift.down hxy)

/-- A dependent family of readouts over all finite types and coefficient rows. -/
noncomputable def registration : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
    (@recovery_iff.{u,v,w}) (Realization signature.{u,v,w}) Unit Unit where
  unitName := `Reg.D5.S3.Observer.Separation.ModeDependentPermutationRecovery.recovery
  realizationName := `Reg.D5.S3.Observer.Separation.ModeDependentPermutationRecovery.staging
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨staging⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p s => readout p.a p.b p.x s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.ModeDependentPermutationRecovery
    definition := none
    coordinates := #[0, 1, 2, 6, 7, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "arg", "body", "body", "fn", "arg", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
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

end Reg.D5.S3.Observer.Separation.ModeDependentPermutationRecovery
