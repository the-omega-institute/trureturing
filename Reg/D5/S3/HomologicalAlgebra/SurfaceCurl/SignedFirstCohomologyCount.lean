import D5.S3.HomologicalAlgebra.SurfaceCurl.SignedFirstCohomologyCount
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.Support.SurfaceCurl.TwoFaceSurface
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the relation that joins vertices of the edge graph, whose classes are counted. The
rejected realization joins no two vertices, not even a vertex with itself. -/

compile_only_with_mathlib

namespace Reg.D5.S3.HomologicalAlgebra.SurfaceCurl.SignedFirstCohomologyCount

open _root_.D5.S3.HomologicalAlgebra.SurfaceCurl.SignedFirstCohomologyCount
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (Multigraph Enumeration GroupOps)
open Omega.FiniteCount (HasCard HasCount)
open _root_.Reg.Support.SurfaceCurl.TwoFaceSurface

noncomputable section

namespace Counts

universe u v w x

set_option linter.checkUnivs false in
private abbrev Params := Σ E : Type u, Σ V : Type x, Multigraph E V

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature Params.{u, x} (fun p => p.2.1)
    (fun p => p.2.1 → Prop)

private def actual : Realization sig.{u, x} :=
  realize sig (fun _ p a => p.2.2.Linked a)
    (fun e => nomatch e)

/-- No two vertices are linked. -/
private def rejected : Realization sig.{u, x} :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

/-- One vertex with one loop. -/
private abbrev loop : Multigraph PUnit.{u + 1} PUnit.{x + 1} where
  edges := surface.{u, 0}.edges
  test := ⟨fun _ _ => true, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  source _ := ⟨⟩
  target _ := ⟨⟩

private theorem two_bits : HasCard (Eq (α := ULift.{w} Bool)) 2 := by
  refine ⟨[⟨false⟩, ⟨true⟩], ⟨fun _ _ => trivial, ?_, ?_⟩, rfl⟩
  · refine ⟨fun b hb h => ?_, fun b hb => ?_, trivial⟩
    · subst h
      cases hb with
      | tail _ h => cases h
    · cases hb
  · rintro ⟨_ | _⟩ _
    · exact ⟨_, .head _, rfl⟩
    · exact ⟨_, .tail _ (.head _), rfl⟩

private theorem one_vertex : HasCard (Eq (α := PUnit.{x + 1})) 1 :=
  Omega.FiniteCount.hasCount_one ⟨⟩ trivial fun _ _ => rfl

/-- Two vertices with a loop at the first one. -/
private abbrev apart : Multigraph PUnit.{u + 1} (ULift.{x} Bool) where
  edges := surface.{u, 0}.edges
  test := test
  source _ := ⟨false⟩
  target _ := ⟨false⟩

private theorem apart_linked {a b : ULift.{x} Bool} (h : apart.{u, x}.Linked a b) : a = b := by
  induction h with
  | edge _ => rfl
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ first second => exact first.trans second

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, x}
  Law R := ∀ {E : Type u} {F : Type v} (M : Multigraph E F) (sign : E → Omega.Bool)
    {V : Type x} (N : Multigraph E V) {A : Type w} {relation : A → A → Prop}
    {G : GroupOps A relation} (law : G.CommLaws) (_ : Enumeration F) (S : F → Prop)
    {n v : Omega.Nat} (_ : HasCard G.eqv n) (_ : HasCard (Omega.Eq (α := V)) v)
    (_ : ∀ f, Omega.Or (Omega.Not (S f)) (Omega.Not (Omega.Not (S f)))),
    Omega.And (Omega.Exists (HasCount G.eqv (fun a => G.eqv (G.add a a) G.zero)))
      (Omega.And (Omega.Exists (HasCard (Omega.Eq (α := E))))
        (Omega.And (Omega.Exists (HasCard (R.readout () ⟨E, V, N⟩)))
          (Omega.And
            (Omega.Exists (HasCount (Omega.Eq (α := F)) (fun f => Omega.Not (S f))))
            (Omega.And
              (Omega.Exists (HasCount M.Linked
                (fun q => Omega.And (M.Avoids S q) (M.Orientable sign q))))
              (Omega.And
                (Omega.Exists (HasCount M.Linked
                  (fun q => Omega.And (M.Avoids S q) (Omega.Not (M.Orientable sign q)))))
                (Omega.Exists (HasCard (M.firstCohomology sign N law S).eqv)))))))

private theorem rejected_law : ¬ arena.{u, v, w, x}.Law rejected := by
  intro h
  obtain ⟨_, _, ⟨_, _, related⟩, _⟩ := (h surface.{u, v} (fun _ => false) loop.{u, x}
    bits_laws.{w} faces (fun _ => False) two_bits one_vertex (fun _ => .inl id)).2.2.1
  obtain ⟨_, _, no⟩ := related ⟨⟩ trivial
  exact no

private theorem dependence : ObservationalDependence sig.{u, x} actual := by
  intro _
  refine ⟨⟨PUnit, ULift Bool, apart⟩, ⟨false⟩, ⟨true⟩, fun h => ?_⟩
  exact bit_ne_zero (apart_linked ((iff_of_eq (congrFun h ⟨true⟩)).2 (.refl _))).symm

def source : Registration arena.{u, v, w, x} (type_of% @counts_exist.{u, v, w, x}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@counts_exist, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@counts_exist.{u, v, w, x}) (Realization sig.{u, x}) Unit Unit where
  unitName := .str ``counts_exist "audit"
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
  readout := some (realize sig (fun _ p a => p.2.2.Linked a)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.SurfaceCurl.SignedFirstCohomologyCount
    definition := none
    coordinates := #[0, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg",
        "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Counts

end

end Reg.D5.S3.HomologicalAlgebra.SurfaceCurl.SignedFirstCohomologyCount
