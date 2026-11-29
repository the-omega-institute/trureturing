import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.StatisticalMechanics.FiniteStateWorkPathBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Reg.D5.S3.StatisticalMechanics.FiniteStateWorkPathBound

open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation hiding Cycle
open _root_.D5.S3.StatisticalMechanics

universe u v

noncomputable def signature : DependentFamily.Signature where
  Params := Σ R : Type v, R → ℝ
  State := fun p => p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def actual : DependentFamily.Realization signature.{v} :=
  DependentFamily.realize signature (fun _ p x => p.2 x) (fun e => nomatch e)

noncomputable def arena : DependentFamily.Arena where
  signature := signature.{v}
  Law := fun realization =>
    ∀ {B : Type u} {R : Type v} [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R]
      (stages : List (FiniteStateWorkCapacityRefutation.Cycle (B × R))) (tape : List B) (initialBlock : B) (μ : R → ℝ),
      (∑ p, tapePathProbability stages tape initialBlock μ p) =
        Finset.sum (Finset.univ : Finset R)
          (fun x : R => show ℝ from realization.readout () ⟨R, μ⟩ x)

abbrev sourceScope := type_of% (@tapePathProbability_sum.{u, v})

theorem source_bridge : sourceScope.{u, v} ↔ arena.{u, v}.Law actual := Iff.rfl

noncomputable def erased : DependentFamily.Realization signature.{v} :=
  DependentFamily.realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

theorem erased_fails : ¬ arena.{u, v}.Law erased := by
  intro h
  have he := @h PUnit.{u+1} PUnit.{v+1} _ _ _ _ [] [] PUnit.unit (fun _ => 1)
  rw [tapePathProbability_sum] at he
  have hzero : (1 : ℝ) = 0 := by simpa [erased, DependentFamily.realize] using he
  exact one_ne_zero hzero

noncomputable def family : DependentFamily.Registration arena.{u, v} sourceScope.{u, v} where
  actual := actual
  bridge := source_bridge
  variation := ⟨tapePathProbability_sum, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j hji
      exact (hji (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨ULift.{v} Bool, fun x => if x.down then 1 else 0⟩, ⟨false⟩, ⟨true⟩, ?_⟩
    change (0 : ℝ) ≠ 1
    exact zero_ne_one

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@tapePathProbability_sum.{u, v}) (DependentFamily.Realization signature.{v}) Unit Unit where
  unitName := `D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation.tapePathProbability_sum.__information_unit
  realizationName := `Reg.D5.S3.StatisticalMechanics.FiniteStateWorkPathBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature (fun _ p x => p.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.FiniteStateWorkPathBound
    definition := none
    coordinates := #[1, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.FiniteStateWorkPathBound
