import D5.S3.HomologicalAlgebra.SurfaceCurl.SignedSecondCohomology
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.Support.SurfaceCurl.TwoFaceSurface
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the sums over the linked classes and of the signed curl. The rejected realizations
replace each of them by zero. One edge between two faces refutes them. -/

compile_only_with_mathlib

namespace Reg.D5.S3.HomologicalAlgebra.SurfaceCurl.SignedSecondCohomology

open _root_.D5.S3.HomologicalAlgebra.SurfaceCurl.SignedSecondCohomology
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (Multigraph Enumeration GroupOps)
open _root_.Reg.Support.SurfaceCurl.TwoFaceSurface

noncomputable section

namespace ClassSums

universe u v w

set_option linter.checkUnivs false in
private abbrev Params := Σ E : Type u, Σ F : Type v, Σ _ : Multigraph E F, Σ A : Type w,
  Σ relation : A → A → Prop, Σ _ : GroupOps A relation, Σ _ : Enumeration F, F → F → Omega.Bool

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature Params.{u, v, w} (fun p => p.2.1 → p.2.2.2.1)
    (fun p => Omega.Prod (p.2.1 → p.2.2.2.1) (p.2.1 → p.2.2.2.1))

private def actual : Realization sig.{u, v, w} :=
  realize sig (fun _ p v =>
      p.2.2.1.totals p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 v)
    (fun e => nomatch e)

/-- All sums are replaced by zero. -/
private def rejected : Realization sig.{u, v, w} :=
  realize sig (fun _ p _ =>
      ⟨fun _ => p.2.2.2.2.2.1.zero, fun _ => p.2.2.2.2.2.1.zero⟩) (fun e => nomatch e)

/-- The value one at the left face and zero at the right face. -/
private def left (f : ULift.{v} Bool) : ULift.{w} Bool := ⟨!f.down⟩

/-- Both faces have the same signed curl when the sign is plus. -/
private theorem curl_same (c : PUnit.{u + 1} → ULift.{w} Bool) :
    surface.{u, v}.signedCurl bits (fun _ => false) c ⟨false⟩ =
      surface.{u, v}.signedCurl bits (fun _ => false) c ⟨true⟩ := by
  have h : ∀ a : ULift.{w} Bool,
      bits.add (bits.sub a bits.zero) bits.zero = bits.add (bits.sub bits.zero a) bits.zero := by
    rintro ⟨_ | _⟩ <;> rfl
  exact h (c ⟨⟩)

private theorem no_common_value (a b : ULift.{w} Bool)
    (h : bits.sub a one = bits.sub b bits.zero) (g : bits.sub a bits.zero = bits.sub b bits.zero) :
    False := by
  rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;>
    first
    | exact bit_ne_zero h
    | exact bit_ne_zero h.symm
    | exact bit_ne_zero g
    | exact bit_ne_zero g.symm

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v, w}
  Law R := ∀ {E : Type u} {F : Type v} (M : Multigraph E F) (sign : E → Omega.Bool)
    {A : Type w} {relation : A → A → Prop} {G : GroupOps A relation} (_ : G.CommLaws) (faces : Enumeration F) (S : F → Prop) (_ : M.MeetsOrAvoids S)
    (ε : F → F → Omega.Bool)
    (_ : ∀ q, M.OrientableClass sign S q → M.Orients sign q (ε q)),
    Omega.And (M.secondCohomology sign G S).CommLaws
      (Omega.And (M.classValues sign G S).CommLaws
        ((M.secondCohomology sign G S).IsIso (M.classValues sign G S)
          (R.readout () ⟨E, F, M, A, relation, G, faces, ε⟩) (M.spread sign G ε)))

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  have g := (h surface.{u, v} (fun _ => false) bits_laws.{w} faces (fun _ => False)
    (fun _ => .inr fun _ _ => id) (fun _ _ => false) (fun _ _ _ _ => rfl)).2.2.2.2.1
  obtain ⟨c, hc⟩ := g left
  obtain ⟨d, hd⟩ := g fun _ => bits.zero
  exact no_common_value _ _
    ((hc ⟨false⟩ id).symm.trans ((curl_same c).trans (hc ⟨true⟩ id)))
    ((hd ⟨false⟩ id).symm.trans ((curl_same d).trans (hd ⟨true⟩ id)))

private theorem dependence : ObservationalDependence sig.{u, v, w} actual := by
  intro _
  refine ⟨⟨PUnit, ULift Bool, surface, ULift Bool, Eq, bits, faces, fun _ _ => false⟩,
    left, fun _ => bits.zero, fun h => ?_⟩
  exact bit_ne_zero (congrFun (congrArg Omega.Prod.fst h) ⟨false⟩)

def source : Registration arena.{u, v, w} (type_of% @class_sums_classify.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@class_sums_classify, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@class_sums_classify.{u, v, w}) (Realization sig.{u, v, w}) Unit Unit where
  unitName := .str ``class_sums_classify "audit"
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
  readout := some (realize sig (fun _ p v =>
      p.2.2.1.totals p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 v)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.SurfaceCurl.SignedSecondCohomology
    definition := none
    coordinates := #[0, 1, 2, 4, 5, 6, 8, 11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ClassSums

namespace Restriction

universe u v w

set_option linter.checkUnivs false in
private abbrev Params := Σ E : Type u, Σ F : Type v, Σ _ : Multigraph E F, Σ _ : E → Omega.Bool, Σ A : Type w,
  Σ relation : A → A → Prop, GroupOps A relation

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature Params.{u, v, w} (fun p => p.1 → p.2.2.2.2.1)
    (fun p => p.2.1 → p.2.2.2.2.1)

private def actual : Realization sig.{u, v, w} :=
  realize sig (fun _ p c => p.2.2.1.signedCurl p.2.2.2.2.2.2 p.2.2.2.1 c)
    (fun e => nomatch e)

/-- The signed curl is replaced by zero. -/
private def rejected : Realization sig.{u, v, w} :=
  realize sig (fun _ p _ _ => p.2.2.2.2.2.2.zero) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v, w}
  Law R := ∀ {E : Type u} {F : Type v} (M : Multigraph E F) (sign : E → Omega.Bool)
    {A : Type w} {relation : A → A → Prop} {G : GroupOps A relation} (_ : G.CommLaws) (_ : Enumeration F) (S : F → Omega.Bool),
    Omega.And (M.MeetsOrAvoids (fun f => Omega.Eq (S f) Omega.Bool.true))
      ((M.secondCohomology sign G (fun f => Omega.Eq (S f) Omega.Bool.true)).IsIso
        ((G.pointwise (Omega.Subtype
            (fun f => Omega.Eq (Omega.Bool.not (S f)) Omega.Bool.true))).quotient
          (fun v => Omega.Exists (fun c : E → A =>
            ∀ f, G.eqv (R.readout () ⟨E, F, M, sign, A, relation, G⟩ c f.val) (v f))))
        (fun v f => v f.val) (G.extend (fun f => Omega.Bool.not (S f))))

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  have g := (h surface.{u, v} (fun _ => false) bits_laws.{w} faces (fun _ => false)).2.1.1
    (fun _ => one) (fun _ => bits.zero) ⟨fun _ => one, fun f _ => by
      rcases f with ⟨_ | _⟩ <;> rfl⟩
  obtain ⟨_, hc⟩ := g
  exact bit_ne_zero (hc ⟨⟨false⟩, rfl⟩).symm

private theorem dependence : ObservationalDependence sig.{u, v, w} actual := by
  intro _
  exact ⟨⟨PUnit, ULift Bool, surface, fun _ => false, ULift Bool, Eq, bits⟩,
    fun _ => one, fun _ => bits.zero, fun h => bit_ne_zero (congrFun h ⟨false⟩)⟩

def source : Registration arena.{u, v, w} (type_of% @restriction_to_remaining_faces.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@restriction_to_remaining_faces, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@restriction_to_remaining_faces.{u, v, w}) (Realization sig.{u, v, w}) Unit Unit where
  unitName := .str ``restriction_to_remaining_faces "audit"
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
  readout := some (realize sig (fun _ p c => p.2.2.1.signedCurl p.2.2.2.2.2.2 p.2.2.2.1 c)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.SurfaceCurl.SignedSecondCohomology
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "fn", "arg", "arg", "body", "arg", "body", "body", "fn", "arg", "fn"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Restriction

end

end Reg.D5.S3.HomologicalAlgebra.SurfaceCurl.SignedSecondCohomology
