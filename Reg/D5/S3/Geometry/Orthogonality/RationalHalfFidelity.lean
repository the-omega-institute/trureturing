import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.Orthogonality.RationalHalfFidelity

/-! Source audit of the quadratic probe on the actual rational matrix. -/

namespace Reg.D5.S3.Geometry.Orthogonality.RationalHalfFidelity

open _root_.D5.S3.Geometry.Orthogonality.RationalHalfFidelity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature where
  Params := Σ ι : Type, Fintype ι
  State p := Matrix p.1 p.1 ℚ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := (p.1 → ℚ) → ℚ × ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ p => @quadraticProbe p.1 p.2) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ => (0, 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ι : Type} [f : Fintype ι] [DecidableEq ι],
    HalfFidelityLaw (R.readout () ⟨ι, f⟩)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let I : Matrix (Fin 1) (Fin 1) ℚ := 1
  have hg := ((h (ι := Fin 1)).2.1 I 0 (Equiv.refl _)).mp ⟨by simp [HalfAt, erased, realize],
    by simp [HalfAt, erased, realize]⟩
  have impossible := congrArg (fun B : Matrix (Fin 1) (Fin 1) ℚ => B 0 0) hg.2.1
  norm_num [I, Matrix.one_apply] at impossible

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨Fin 1, inferInstance⟩, 0, 1, ?_⟩
  intro h
  have e := congrArg Prod.fst (congrFun h (fun _ => 1))
  change (quadraticProbe (0 : Matrix (Fin 1) (Fin 1) ℚ) (fun _ => 1)).1 =
    (quadraticProbe (1 : Matrix (Fin 1) (Fin 1) ℚ) (fun _ => 1)).1 at e
  simp [quadraticProbe, dotProduct] at e

def family : Registration arena (type_of% @characterization) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@characterization, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, ?_, erased_fails⟩
      · intro j hij
        exact (hij (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@characterization) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Orthogonality.RationalHalfFidelity.characterization.audit
  realizationName := `Reg.D5.S3.Geometry.Orthogonality.RationalHalfFidelity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p => @quadraticProbe p.1 p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Orthogonality.RationalHalfFidelity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Orthogonality.RationalHalfFidelity
