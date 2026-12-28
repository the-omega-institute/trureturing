import D5.S3.HomologicalAlgebra.SurfaceCurl.CurlRange
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.Support.SurfaceCurl.TwoFaceSurface
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the curl and of the property that a curl vanishes at every face. The rejected
realizations replace the curl by zero and let the property hold always. One edge between two faces
refutes them. -/

compile_only_with_mathlib

namespace Reg.D5.S3.HomologicalAlgebra.SurfaceCurl.CurlRange

open _root_.D5.S3.HomologicalAlgebra.SurfaceCurl.CurlRange
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (Multigraph Enumeration GroupOps)
open _root_.Reg.Support.SurfaceCurl.TwoFaceSurface

noncomputable section

namespace Range

universe u v w

set_option linter.checkUnivs false in
private abbrev Params := Σ E : Type u, Σ F : Type v, Σ _ : Multigraph E F, Σ A : Type w,
  Σ relation : A → A → Prop, GroupOps A relation

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature Params.{u, v, w} (fun p => p.1 → p.2.2.2.1)
    (fun p => p.2.1 → p.2.2.2.1)

private def actual : Realization sig.{u, v, w} :=
  realize sig (fun _ p c => p.2.2.1.curl p.2.2.2.2.2 c)
    (fun e => nomatch e)

/-- The curl is replaced by zero. -/
private def rejected : Realization sig.{u, v, w} :=
  realize sig (fun _ p _ _ => p.2.2.2.2.2.zero) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v, w}
  Law R := ∀ {E : Type u} {F : Type v} (M : Multigraph E F) {A : Type w}
    {relation : A → A → Prop} {G : GroupOps A relation} (_ : G.CommLaws) (faces : Enumeration F) (v : F → A),
    Omega.Iff
      (Omega.Exists (fun c : E → A => ∀ f, G.eqv (R.readout () ⟨E, F, M, A, relation, G⟩ c f) (v f)))
      (∀ f, G.eqv (M.classSum G faces f v) G.zero)

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  obtain ⟨_, hc⟩ := (h surface.{u, v} bits_laws.{w} faces (fun _ => one)).2 classSum_one
  exact bit_ne_zero (hc ⟨false⟩).symm

private theorem dependence : ObservationalDependence sig.{u, v, w} actual := by
  intro _
  exact ⟨⟨PUnit, ULift Bool, surface, ULift Bool, Eq, bits⟩,
    fun _ => one, fun _ => bits.zero, fun h => bit_ne_zero (congrFun h ⟨false⟩)⟩

def source : Registration arena.{u, v, w} (type_of% @curl_range_iff_class_sums_zero.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@curl_range_iff_class_sums_zero, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@curl_range_iff_class_sums_zero.{u, v, w}) (Realization sig.{u, v, w}) Unit Unit where
  unitName := .str ``curl_range_iff_class_sums_zero "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p c => p.2.2.1.curl p.2.2.2.2.2 c)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.SurfaceCurl.CurlRange
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "arg", "body", "body", "fn", "arg", "fn"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Range

namespace CurlRelations

universe u v w x

set_option linter.checkUnivs false in
private abbrev Params := Σ E : Type u, Σ F : Type v, Σ _ : Multigraph E F, Σ A : Type w,
  Σ relation : A → A → Prop, GroupOps A relation

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature Params.{u, v, w} (fun p => p.1 → p.2.2.2.1)
    (fun p => p.2.1 → p.2.2.2.1)

private def actual : Realization sig.{u, v, w} :=
  realize sig (fun _ p c => p.2.2.1.curl p.2.2.2.2.2 c)
    (fun e => nomatch e)

/-- The curl is replaced by zero. -/
private def rejected : Realization sig.{u, v, w} :=
  realize sig (fun _ p _ _ => p.2.2.2.2.2.zero) (fun e => nomatch e)

/-- The identity at the left face and zero at the right face. -/
private def values (f : ULift.{v} Bool) (a : ULift.{w} Bool) : ULift.{x} Bool :=
  ⟨!f.down && a.down⟩

private theorem values_hom (f : ULift.{v} Bool) : bits.{w}.IsHom bits.{x} (values f) := by
  constructor
  · rintro _ _ rfl; rfl
  · rintro ⟨a⟩ ⟨b⟩; rcases f with ⟨_ | _⟩ <;> cases a <;> cases b <;> rfl

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v, w}
  Law R := ∀ {E : Type u} {F : Type v} (M : Multigraph E F) {A : Type w}
    {relation : A → A → Prop} {G : GroupOps A relation} (_ : G.CommLaws) {B : Type x}
    {other : B → B → Prop} {H : GroupOps B other} (_ : H.CommLaws) (faces : Enumeration F)
    {a : F → A → B} (_ : ∀ f, G.IsHom H (a f)),
    Omega.Iff
      (∀ c : E → A, H.eqv
        (H.sum faces.list (fun f => a f (R.readout () ⟨E, F, M, A, relation, G⟩ c f))) H.zero)
      (∀ f g, M.Linked f g → ∀ y, H.eqv (a f y) (a g y))

private theorem rejected_law : ¬ arena.{u, v, w, x}.Law rejected := by
  intro h
  have g := (h surface.{u, v} bits_laws.{w} bits_laws.{x} faces values_hom).1 (fun _ => rfl)
    ⟨false⟩ ⟨true⟩ (linked _ _) one
  exact bit_ne_zero g

private theorem dependence : ObservationalDependence sig.{u, v, w} actual := by
  intro _
  exact ⟨⟨PUnit, ULift Bool, surface, ULift Bool, Eq, bits⟩,
    fun _ => one, fun _ => bits.zero, fun h => bit_ne_zero (congrFun h ⟨false⟩)⟩

def source : Registration arena.{u, v, w, x} (type_of% @annihilates_curls_iff_constant_on_classes.{u, v, w, x}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@annihilates_curls_iff_constant_on_classes, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@annihilates_curls_iff_constant_on_classes.{u, v, w, x}) (Realization sig.{u, v, w}) Unit Unit where
  unitName := .str ``annihilates_curls_iff_constant_on_classes "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p c => p.2.2.1.curl p.2.2.2.2.2 c)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.SurfaceCurl.CurlRange
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg", "body", "fn", "arg", "arg", "body",
        "arg", "fn"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CurlRelations

namespace RemovedFaces

universe u v w

set_option linter.checkUnivs false in
private abbrev Params := Σ E : Type u, Σ F : Type v, Σ _ : Multigraph E F, Σ A : Type w,
  Σ relation : A → A → Prop, Σ _ : GroupOps A relation, F → Prop

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature Params.{u, v, w} (fun p => Omega.Subtype (p.2.2.1.ClosedOff p.2.2.2.2.2.1 p.2.2.2.2.2.2))
    (fun p => p.1 → p.2.2.2.1)

private def actual : Realization sig.{u, v, w} :=
  realize sig (fun _ _ c => c.val)
    (fun e => nomatch e)

/-- The edge function under the condition that the curl vanishes everywhere is replaced by zero, so
that every edge function meets the condition. -/
private def rejected : Realization sig.{u, v, w} :=
  realize sig (fun _ p _ _ => p.2.2.2.2.2.1.zero) (fun e => nomatch e)

/-- An edge function on the example surface, where both faces are removed. -/
private def free (c : PUnit.{u + 1} → ULift.{w} Bool) :
    Omega.Subtype (surface.{u, v}.ClosedOff bits.{w} (fun _ => True)) :=
  ⟨c, fun _ outside => (outside trivial).elim⟩

private theorem zero_closed (f : ULift.{v} Bool) :
    surface.{u, v}.curl bits.{w} (fun _ => bits.zero) f = bits.zero := by
  rcases f with ⟨_ | _⟩ <;> rfl

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v, w}
  Law R := ∀ {E : Type u} {F : Type v} (M : Multigraph E F) {A : Type w}
    {relation : A → A → Prop} {G : GroupOps A relation} (law : G.CommLaws) (faces : Enumeration F) (S : F → Prop),
    Omega.And ((M.closedOffGroup law S).quotient (fun c => M.Closed G c.val)).CommLaws
      (Omega.And (M.balancedGroup law faces S).CommLaws
        (((M.closedOffGroup law S).quotient
            (fun c => M.Closed G (R.readout () ⟨E, F, M, A, relation, G, S⟩ c))).IsIso
          (M.balancedGroup law faces S) (M.curlOnClosedOff law faces S)
          (M.liftOfBalanced law faces S)))

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  exact bit_ne_zero ((h surface.{u, v} bits_laws.{w} faces (fun _ => True)).2.2.1.1
    (free fun _ => one) (free fun _ => bits.zero) zero_closed ⟨false⟩)

private theorem dependence : ObservationalDependence sig.{u, v, w} actual := by
  intro _
  exact ⟨⟨PUnit, ULift Bool, surface, ULift Bool, Eq, bits, fun _ => True⟩,
    free fun _ => one, free fun _ => bits.zero, fun h => bit_ne_zero (congrFun h ⟨⟩)⟩

def source : Registration arena.{u, v, w} (type_of% @curl_classifies_removed_faces.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@curl_classifies_removed_faces, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@curl_classifies_removed_faces.{u, v, w}) (Realization sig.{u, v, w}) Unit Unit where
  unitName := .str ``curl_classifies_removed_faces "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ c => c.val)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.SurfaceCurl.CurlRange
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "arg", "fn", "fn", "fn", "fn", "fn", "arg", "arg", "body", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RemovedFaces

end

end Reg.D5.S3.HomologicalAlgebra.SurfaceCurl.CurlRange
