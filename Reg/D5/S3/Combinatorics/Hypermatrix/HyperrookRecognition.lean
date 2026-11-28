import D5.S3.Combinatorics.Hypermatrix.HyperrookRecognition
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Algebra.Field.ULift

/-! Read out the simultaneous permutation orbit on the entire family of binary faces. -/
namespace Reg.D5.S3.Combinatorics.Hypermatrix.HyperrookRecognition

open _root_.D5.S3.Combinatorics.Hypermatrix.HyperrookRecognition
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Relation
open scoped Matrix

universe u

abbrev Params := Σ k : ℕ, Σ F : Type u, Field F

def signature : Signature where
  Params := Params.{u}
  State p := BinaryFaces p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature
    (fun _ p T => @MatrixOrbit p.1 p.2.1 p.2.2 T)
    (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

def arena : Arena where
  signature := signature.{u}
  Law R := ∀ {k : ℕ} (F : Type u) [i : Field F] (T : BinaryFaces k),
    (R.readout () ⟨k, F, i⟩ T ↔ Occupied T.1 ∧ Occupied T.2 ∧
      ∀ r, ¬ TransGen (Edge T) r r) ∧
    (R.readout () ⟨k, F, i⟩ T ↔ Occupied T.1 ∧ Occupied T.2 ∧ LabeledPath T) ∧
    (R.readout () ⟨k, F, i⟩ T ↔ Occupied T.1 ∧ Occupied T.2 ∧
      (FaceMatrix F T.1 - FaceMatrix F T.2).rank = k)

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

private theorem empty_unoccupied : ¬ Occupied emptyFaces.1 := by
  intro h
  obtain ⟨r, hr, _⟩ := h.1 0
  exact Bool.noConfusion hr

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hg := (result (ULift.{u} ℚ) good).1.mp (good_orbit _)
  exact (h (ULift.{u} ℚ) good).1.mpr hg

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨⟨1, ULift.{u} ℚ, inferInstance⟩, good, emptyFaces, ?_⟩
  intro h
  have he : MatrixOrbit (ULift.{u} ℚ) good = MatrixOrbit (ULift.{u} ℚ) emptyFaces := h
  have hb := (result (ULift.{u} ℚ) emptyFaces).1.mp (he.mp (good_orbit _))
  exact empty_unoccupied hb.1

def family : Registration arena.{u} (type_of% @result.{u}) where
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
  readout := some (realize signature (fun _ p T => @MatrixOrbit p.1 p.2.1 p.2.2 T)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hypermatrix.HyperrookRecognition
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Hypermatrix.HyperrookRecognition
