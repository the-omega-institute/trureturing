import D5.S3.Combinatorics.Hypermatrix.HyperrookRecognition
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Algebra.Field.ULift

/-! Read out the rank of the signed face difference on the entire family of binary faces. -/
namespace Reg.D5.S3.Combinatorics.Hypermatrix.HyperrookRecognition

open _root_.D5.S3.Combinatorics.Hypermatrix.HyperrookRecognition
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Relation
open scoped Matrix

universe u

abbrev Params := Σ _ : ℕ, Σ F : Type u, Field F

def signature : Signature where
  Params := Params.{u}
  State p := BinaryFaces p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p T => by
    letI := p.2.2
    exact (FaceMatrix p.2.1 T.1 - FaceMatrix p.2.1 T.2).rank) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => (0 : ℕ)) (fun e => nomatch e)

def arena : Arena where
  signature := signature.{u}
  Law R := ∀ {k : ℕ} (F : Type u) [i : Field F] (T : BinaryFaces k),
    (MatrixOrbit F T ↔ Occupied T.1 ∧ Occupied T.2 ∧
      ∀ r, ¬ TransGen (Edge T) r r) ∧
    (MatrixOrbit F T ↔ Occupied T.1 ∧ Occupied T.2 ∧ LabeledPath T) ∧
    (MatrixOrbit F T ↔ Occupied T.1 ∧ Occupied T.2 ∧ R.readout () ⟨k, F, i⟩ T = k)

private def good : BinaryFaces 1 :=
  (fun r j => decide (r = j.castSucc), fun r j => decide (r = j.succ))

private def emptyFaces : BinaryFaces 1 :=
  (fun _ _ => false, fun _ _ => false)

private theorem good_orbit (F : Type*) [Field F] : MatrixOrbit F good := by
  have hOccupied (f : Fin 1 → Fin 2) :
      Occupied (fun r j => decide (r = f j)) := by
    refine ⟨fun j => ⟨f j, by simp, ?_⟩, fun _ i j _ _ => Subsingleton.elim i j⟩
    intro r h
    simpa using h
  exact (result F good).2.1.mpr
    ⟨hOccupied Fin.castSucc, hOccupied Fin.succ, Equiv.refl _, Equiv.refl _, fun j => by
      simp [good]⟩

private theorem good_rank (F : Type*) [Field F] :
    (FaceMatrix F good.1 - FaceMatrix F good.2).rank = 1 :=
  ((result F good).2.2.mp (good_orbit F)).2.2

private theorem empty_rank (F : Type*) [Field F] :
    (FaceMatrix F emptyFaces.1 - FaceMatrix F emptyFaces.2).rank = 0 := by
  change (FaceMatrix F emptyFaces.1 - FaceMatrix F emptyFaces.1).rank = 0
  rw [sub_self, Matrix.rank_zero]

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hr := ((h (ULift.{u} ℚ) good).2.2.mp (good_orbit _)).2.2
  change (0 : ℕ) = 1 at hr
  exact Nat.zero_ne_one hr

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨⟨1, ULift.{u} ℚ, inferInstance⟩, good, emptyFaces, ?_⟩
  intro h
  change (FaceMatrix (ULift.{u} ℚ) good.1 - FaceMatrix (ULift.{u} ℚ) good.2).rank =
    (FaceMatrix (ULift.{u} ℚ) emptyFaces.1 - FaceMatrix (ULift.{u} ℚ) emptyFaces.2).rank at h
  rw [good_rank, empty_rank] at h
  exact Nat.one_ne_zero h

noncomputable def family : Registration arena.{u} (type_of% @result.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

noncomputable def orbitRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, u+1, 0, 0, 0, 0, 0}
      (@result.{u}) (Realization signature.{u}) Type Unit where
  unitName := `D5.S3.Combinatorics.Hypermatrix.HyperrookRecognition.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hypermatrix.HyperrookRecognition.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hypermatrix.HyperrookRecognition
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Hypermatrix.HyperrookRecognition
