import D5.S3.HomologicalAlgebra.SurfaceCurl.BipyramidCohomology
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.Support.SurfaceCurl.TwoFaceSurface
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the curl on the bipyramid. The rejected realizations replace the curl by zero. The
bipyramid with one rim vertex and the group with two elements refute them. -/

compile_only_with_mathlib

namespace Reg.D5.S3.HomologicalAlgebra.SurfaceCurl.BipyramidCohomology

open _root_.D5.S3.HomologicalAlgebra.SurfaceCurl.BipyramidCohomology
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (Cycle GroupOps Multigraph)
open Omega.Multigraph
open _root_.Reg.Support.SurfaceCurl.TwoFaceSurface (bits bits_laws bit_ne_zero one)

noncomputable section

universe u w

/-- The cycle of length one. -/
private abbrev loop : Cycle PUnit.{u + 1} where
  enum := ⟨⟨fun _ _ => true, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩, [⟨⟩], fun _ => rfl⟩
  base := ⟨⟩
  next i := i
  prev i := i
  next_prev _ := rfl
  prev_next _ := rfl
  induct _ h _ _ := h

/-- The value one on the rim edge and zero on the edges at the poles. -/
private def rim (e : Omega.Sum PUnit.{u + 1} (Omega.Prod Omega.Bool PUnit.{u + 1})) :
    ULift.{w} Bool :=
  match e with
  | .inl _ => one
  | .inr _ => bits.zero

private theorem curl_rim (f : Omega.Prod Omega.Bool PUnit.{u + 1}) :
    (bipyramid loop.{u}).curl bits.{w} rim f = one := by
  rcases f with ⟨_ | _, _⟩ <;> rfl

namespace FaceEquations

set_option linter.checkUnivs false in
private abbrev Params := Σ I : Type u, Σ _ : Cycle I, Σ A : Type w,
  Σ relation : A → A → Prop, GroupOps A relation

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature Params.{u, w} (fun p => Omega.Sum p.1 (Omega.Prod Omega.Bool p.1) → p.2.2.1)
    (fun p => Omega.Prod Omega.Bool p.1 → p.2.2.1)

private def actual : Realization sig.{u, w} :=
  realize sig (fun _ p c => (bipyramid p.2.1).curl p.2.2.2.2 c)
    (fun e => nomatch e)

/-- The curl at the pole `false` is replaced by zero. -/
private def rejected : Realization sig.{u, w} :=
  realize sig (fun _ p _ _ => p.2.2.2.2.zero) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, w}
  Law R := ∀ {I : Type u} (C : Cycle I) {A : Type w} {relation : A → A → Prop}
    {G : GroupOps A relation} (_ : G.CommLaws) (c : Omega.Sum I (Omega.Prod Omega.Bool I) → A) (i : I),
    Omega.And
      (G.eqv (R.readout () ⟨I, C, A, relation, G⟩ c ⟨.false, i⟩)
        (G.sub (G.add (c (.inl i)) (c (.inr ⟨.false, i⟩))) (c (.inr ⟨.false, C.next i⟩))))
      (G.eqv ((bipyramid C).curl G c ⟨.true, i⟩)
        (G.sub (G.sub (c (.inr ⟨.true, C.next i⟩)) (c (.inl i))) (c (.inr ⟨.true, i⟩))))

private theorem rejected_law : ¬ arena.{u, w}.Law rejected := by
  intro h
  exact bit_ne_zero (h loop.{u} bits_laws.{w} rim ⟨⟩).1.symm

private theorem dependence : ObservationalDependence sig.{u, w} actual := by
  intro _
  exact ⟨⟨PUnit, loop, ULift Bool, Eq, bits⟩, rim, fun _ => bits.zero, fun h =>
    bit_ne_zero ((curl_rim _).symm.trans (congrFun h ⟨false, ⟨⟩⟩))⟩

def source : Registration arena.{u, w} (type_of% @curl_at_faces.{u, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@curl_at_faces, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@curl_at_faces.{u, w}) (Realization sig.{u, w}) Unit Unit where
  unitName := .str ``curl_at_faces "audit"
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
  readout := some (realize sig (fun _ p c => (bipyramid p.2.1).curl p.2.2.2.2 c)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.SurfaceCurl.BipyramidCohomology
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn",
        "arg", "fn"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FaceEquations

namespace Exactness

set_option linter.checkUnivs false in
private abbrev Params := Σ I : Type u, Σ _ : Cycle I, Σ A : Type w,
  Σ relation : A → A → Prop, GroupOps A relation

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature Params.{u, w} (fun p => Omega.Sum p.1 (Omega.Prod Omega.Bool p.1) → p.2.2.1)
    (fun p => Omega.Prod Omega.Bool p.1 → p.2.2.1)

private def actual : Realization sig.{u, w} :=
  realize sig (fun _ p c => (bipyramid p.2.1).curl p.2.2.2.2 c)
    (fun e => nomatch e)

/-- The curl is replaced by zero. -/
private def rejected : Realization sig.{u, w} :=
  realize sig (fun _ p _ _ => p.2.2.2.2.zero) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, w}
  Law R := ∀ {I : Type u} (C : Cycle I) {A : Type w} {relation : A → A → Prop}
    {G : GroupOps A relation} (_ : G.CommLaws),
    Omega.And (∀ g : Omega.Sum Omega.Bool I → A,
        Omega.Iff (∀ e, G.eqv ((bipyramidEdges C).gradient G g e) G.zero)
          (Omega.Exists (fun a => ∀ v, G.eqv (g v) a)))
      (Omega.And (∀ c : Omega.Sum I (Omega.Prod Omega.Bool I) → A,
          Omega.Iff ((bipyramid C).Closed G c) ((bipyramidEdges C).IsGradient G c))
        (∀ v : Omega.Prod Omega.Bool I → A,
          Omega.Iff
            (Omega.Exists (fun c : Omega.Sum I (Omega.Prod Omega.Bool I) → A =>
              ∀ f, G.eqv (R.readout () ⟨I, C, A, relation, G⟩ c f) (v f)))
            (G.eqv (G.sum (bipyramidFaces C).list v) G.zero)))

private theorem rejected_law : ¬ arena.{u, w}.Law rejected := by
  intro h
  obtain ⟨_, hc⟩ := ((h loop.{u} bits_laws.{w}).2.2 (fun _ => one)).2 rfl
  exact bit_ne_zero (hc ⟨false, ⟨⟩⟩).symm

private theorem dependence : ObservationalDependence sig.{u, w} actual := by
  intro _
  exact ⟨⟨PUnit, loop, ULift Bool, Eq, bits⟩, rim, fun _ => bits.zero, fun h =>
    bit_ne_zero ((curl_rim _).symm.trans (congrFun h ⟨false, ⟨⟩⟩))⟩

def source : Registration arena.{u, w} (type_of% @kernels_and_ranges.{u, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kernels_and_ranges, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kernels_and_ranges.{u, w}) (Realization sig.{u, w}) Unit Unit where
  unitName := .str ``kernels_and_ranges "audit"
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
  readout := some (realize sig (fun _ p c => (bipyramid p.2.1).curl p.2.2.2.2 c)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.SurfaceCurl.BipyramidCohomology
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "body", "fn", "arg",
        "arg", "body", "body", "fn", "arg", "fn"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Exactness

namespace RemovedFaces

set_option linter.checkUnivs false in
private abbrev Params := Σ I : Type u, Σ _ : Cycle I, Σ A : Type w,
  Σ relation : A → A → Prop, Σ _ : GroupOps A relation, Omega.Prod Omega.Bool I → Omega.Bool

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature Params.{u, w} (fun p =>
    Omega.Subtype ((bipyramid p.2.1).ClosedOff p.2.2.2.2.1
      (fun f => Omega.Eq (p.2.2.2.2.2 f) Omega.Bool.true)))
    (fun p => Omega.Prod Omega.Bool p.1 → p.2.2.1)

private def actual : Realization sig.{u, w} :=
  realize sig (fun _ p c => (bipyramid p.2.1).curl p.2.2.2.2.1 c.val)
    (fun e => nomatch e)

/-- The curl at the removed faces is replaced by zero. -/
private def rejected : Realization sig.{u, w} :=
  realize sig (fun _ p _ _ => p.2.2.2.2.1.zero) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, w}
  Law R := ∀ {I : Type u} (C : Cycle I) {A : Type w} {relation : A → A → Prop}
    {G : GroupOps A relation} (law : G.CommLaws) (S : Omega.Prod Omega.Bool I → Omega.Bool)
    (f₀ : Omega.Prod Omega.Bool I) (removed : Omega.Eq (S f₀) Omega.Bool.true),
    Omega.And
      (((bipyramid C).closedOffGroup law (fun f => Omega.Eq (S f) Omega.Bool.true)).quotient
        (fun c => (bipyramidEdges C).IsGradient G c.val)).CommLaws
      ((((bipyramid C).closedOffGroup law (fun f => Omega.Eq (S f) Omega.Bool.true)).quotient
          (fun c => (bipyramidEdges C).IsGradient G c.val)).IsIso
        (G.functionsOn (fun f => Omega.And (Omega.Eq (S f) Omega.Bool.true)
          (Omega.Not (Omega.Eq f f₀))))
        (fun c => R.readout () ⟨I, C, A, relation, G, S⟩ c)
        ((bipyramid C).removedLift law (bipyramidFaces C) (bipyramid_linked C) S f₀ removed))

private theorem rejected_law : ¬ arena.{u, w}.Law rejected := by
  intro h
  have g := (h loop.{u} bits_laws.{w} (fun _ => true) ⟨false, ⟨⟩⟩ rfl).2.2.2.2
    (fun _ => one) ⟨true, ⟨⟩⟩ ⟨rfl, fun e => nomatch e⟩
  exact bit_ne_zero g.symm

private theorem dependence : ObservationalDependence sig.{u, w} actual := by
  intro _
  exact ⟨⟨PUnit, loop, ULift Bool, Eq, bits, fun _ => true⟩,
    ⟨rim, fun _ outside => (outside rfl).elim⟩,
    ⟨fun _ => bits.zero, fun _ outside => (outside rfl).elim⟩, fun h =>
    bit_ne_zero ((curl_rim _).symm.trans (congrFun h ⟨false, ⟨⟩⟩))⟩

def source : Registration arena.{u, w} (type_of% @cohomology_with_removed_faces.{u, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cohomology_with_removed_faces, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cohomology_with_removed_faces.{u, w}) (Realization sig.{u, w}) Unit Unit where
  unitName := .str ``cohomology_with_removed_faces "audit"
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
  readout := some (realize sig (fun _ p c => (bipyramid p.2.1).curl p.2.2.2.2.1 c.val)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.SurfaceCurl.BipyramidCohomology
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "fn", "arg", "body"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RemovedFaces

end

end Reg.D5.S3.HomologicalAlgebra.SurfaceCurl.BipyramidCohomology
