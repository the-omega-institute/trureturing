import D5.S3.Quantum.Algebra.Comparison.SectorProjectionBounds
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.Support.RealScalarLift

open scoped InnerProductSpace
open _root_.D5.S3.Quantum.Algebra.Comparison.SectorProjectionBounds
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

namespace Reg.D5.S3.Quantum.Algebra.Comparison.SectorProjectionBounds

universe u v w

set_option linter.checkUnivs false in
private abbrev Params :=
  (K : Type u) × (f : RCLike K) × (J : Type v) × (_ft : Fintype J) ×
    ((V : J → Type w) × (n : ∀ j, NormedAddCommGroup (V j)) ×
      (_sp : ∀ j, @InnerProductSpace K (V j) f (n j).toSeminormedAddCommGroup) ×
      (∀ j, V j))

private abbrev State (p : Params.{u,v,w}) := ∀ j, p.2.2.2.2.1 j

set_option linter.checkUnivs false in
private abbrev sig := signature Params.{u,v,w} State (fun _ => ℝ)

private def zeroReadout : (p : Params.{u,v,w}) → State p → ℝ
  | ⟨K, f, J, ft, V, n, sp, x⟩, y =>
    letI : RCLike K := f
    letI : Fintype J := ft
    letI : ∀ j, NormedAddCommGroup (V j) := n
    letI : ∀ j, InnerProductSpace K (V j) := sp
    ∑ j, (‖y j‖ ^ 2 - ‖⟪x j, y j⟫_K‖ ^ 2 / ‖x j‖ ^ 2)

private def gapReadout : (p : Params.{u,v,w}) → State p → ℝ
  | ⟨K, f, J, ft, V, n, sp, x⟩, y =>
    letI : RCLike K := f
    letI : Fintype J := ft
    letI : ∀ j, NormedAddCommGroup (V j) := n
    letI : ∀ j, InnerProductSpace K (V j) := sp
    ∑ j, ((‖y j‖ ^ 2 - ‖x j‖ ^ 2 +
      Real.sqrt ((‖x j‖ ^ 2 + ‖y j‖ ^ 2) ^ 2 - 4 * ‖⟪x j, y j⟫_K‖ ^ 2)) / 2)

private def zeroActual : Realization sig.{u,v,w} :=
  realize sig (fun _ => zeroReadout) (fun e => nomatch e)

private def gapActual : Realization sig.{u,v,w} :=
  realize sig (fun _ => gapReadout) (fun e => nomatch e)

private def rejected : Realization sig.{u,v,w} :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev zeroArena : Arena where
  signature := sig.{u,v,w}
  Law Q := ∀ {K : Type u} [f : RCLike K] {J : Type v} [ft : Fintype J] {V : J → Type w}
    [n : ∀ j, NormedAddCommGroup (V j)] [sp : ∀ j, InnerProductSpace K (V j)]
    (x y : ∀ j, V j),
    IsGreatest {t | ∃ P : ∀ j, Projectable K (V j), (∑ j, mass (P j) (x j)) = 0 ∧
        (∑ j, mass (P j) (y j)) = t}
      (Q.readout () ⟨K, f, J, ft, V, n, sp, x⟩ y)

set_option linter.checkUnivs false in
private abbrev gapArena : Arena where
  signature := sig.{u,v,w}
  Law Q := ∀ {K : Type u} [f : RCLike K] {J : Type v} [ft : Fintype J] {V : J → Type w}
    [n : ∀ j, NormedAddCommGroup (V j)] [sp : ∀ j, InnerProductSpace K (V j)]
    (x y : ∀ j, V j),
    IsGreatest {t | ∃ P : ∀ j, Projectable K (V j),
        (∑ j, (mass (P j) (y j) - mass (P j) (x j))) = t}
      (Q.readout () ⟨K, f, J, ft, V, n, sp, x⟩ y)

private abbrev Scalar := ULift.{u} ℝ
private abbrev Sector := ULift.{v} Unit
private abbrev Line := ULift.{w} ℝ

private abbrev params : Params.{u,v,w} :=
  ⟨Scalar.{u}, inferInstance, Sector.{v}, inferInstance, fun _ => Line.{w},
    fun _ => inferInstance, fun _ => inferInstance, 0⟩

private theorem zeroBad : ¬ zeroArena.{u,v,w}.Law rejected := by
  intro h
  obtain ⟨P, _, hp⟩ := (h (K := Scalar.{u}) (J := Sector.{v}) (V := fun _ => Line.{w}) 0 0).1
  simp [mass, rejected, realize] at hp

private theorem gapBad : ¬ gapArena.{u,v,w}.Law rejected := by
  intro h
  obtain ⟨P, hp⟩ := (h (K := Scalar.{u}) (J := Sector.{v}) (V := fun _ => Line.{w}) 0 0).1
  simp [mass, rejected, realize] at hp

private theorem zeroDep : ObservationalDependence sig.{u,v,w} zeroActual := by
  intro _
  refine ⟨params.{u,v,w}, 0, (fun _ => 1), ?_⟩
  change zeroReadout params.{u,v,w} 0 ≠ zeroReadout params.{u,v,w} (fun _ => 1)
  simp [zeroReadout, inner_zero_left]

private theorem gapDep : ObservationalDependence sig.{u,v,w} gapActual := by
  intro _
  refine ⟨params.{u,v,w}, 0, (fun _ => 1), ?_⟩
  change gapReadout params.{u,v,w} 0 ≠ gapReadout params.{u,v,w} (fun _ => 1)
  norm_num [gapReadout, inner_zero_left]

def zeroSource : Registration zeroArena.{u,v,w} (type_of% @zero_mass_maximum.{u,v,w}) where
  actual := zeroActual
  bridge := Iff.rfl
  variation := ⟨zero_mass_maximum, rejected, zeroBad⟩
  sensitivity := sensitivity zeroArena.Law zeroActual rejected zeroBad
  dependence := zeroDep

def gapSource : Registration gapArena.{u,v,w} (type_of% @gap_maximum.{u,v,w}) where
  actual := gapActual
  bridge := Iff.rfl
  variation := ⟨gap_maximum, rejected, gapBad⟩
  sensitivity := sensitivity gapArena.Law gapActual rejected gapBad
  dependence := gapDep

def zeroRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zero_mass_maximum.{u,v,w}) (Realization sig.{u,v,w}) Unit Unit where
  unitName := .str ``zero_mass_maximum "audit"
  realizationName := ``zeroSource
  realizationSource := none
  generated := false
  arena := .source ⟨zeroArena.{u,v,w}⟩
  objectArena := .source ⟨zeroArena.{u,v,w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source zeroArena.{u,v,w} ⟨zeroSource.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig zeroActual.readout zeroActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.Comparison.SectorProjectionBounds
    definition := none
    coordinates := #[0, 2, 4, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def gapRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gap_maximum.{u,v,w}) (Realization sig.{u,v,w}) Unit Unit where
  unitName := .str ``gap_maximum "audit"
  realizationName := ``gapSource
  realizationSource := none
  generated := false
  arena := .source ⟨gapArena.{u,v,w}⟩
  objectArena := .source ⟨gapArena.{u,v,w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source gapArena.{u,v,w} ⟨gapSource.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig gapActual.readout gapActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.Comparison.SectorProjectionBounds
    definition := none
    coordinates := #[0, 2, 4, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Algebra.Comparison.SectorProjectionBounds
