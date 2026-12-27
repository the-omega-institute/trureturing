import D5.S3.Combinatorics.BinaryCochains.TripartiteGradient
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the edge labelling in the criterion for a gradient. The rejected realization
replaces the labelling under the curl by zero. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Combinatorics.BinaryCochains.TripartiteGradient

open _root_.D5.S3.Combinatorics.BinaryCochains.TripartiteGradient
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega.BinaryCochain (Edge Potential d0 d1)
open Omega.BooleanColoringParity renaming xor → parity

noncomputable section

namespace ZeroCurlIffGradient

universe u v w

set_option linter.checkUnivs false in
private abbrev Params := Σ _ : Type u, Σ _ : Type v, Type w

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature Params.{u, v, w} (fun p => Edge p.1 p.2.1 p.2.2) (fun p => Edge p.1 p.2.1 p.2.2)

private def actual : Realization sig.{u, v, w} :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- The edge labelling under the curl is replaced by the zero labelling. -/
private def rejected : Realization sig.{u, v, w} :=
  realize sig (fun _ _ _ => .zero) (fun e => nomatch e)

/-- One triangle whose first edge alone has value one. -/
private def single : Edge PUnit.{u + 1} PUnit.{v + 1} PUnit.{w + 1} :=
  ⟨fun _ _ => true, fun _ _ => false, fun _ _ => false⟩

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v, w}
  Law R := ∀ {A : Type u} {B : Type v} {C : Type w} (_ : A) (_ : B) (_ : C) (f : Edge A B C),
      Omega.Iff
        (∀ a b c, Omega.Eq (d1 (R.readout () ⟨A, B, C⟩ f) a b c) Omega.Bool.false)
        (Omega.Exists fun g : Potential A B C => Edge.Same f (d0 g))

private theorem no_gradient : ∀ a b c : Bool,
    true = parity a b → false = parity a c → false = parity b c → False := by decide

private theorem rejected_law : ¬ arena.Law rejected.{u, v, w} := by
  intro h
  obtain ⟨g, hab, hac, hbc⟩ := (h ⟨⟩ ⟨⟩ ⟨⟩ single).1 (fun _ _ _ => rfl)
  exact no_gradient (g.a ⟨⟩) (g.b ⟨⟩) (g.c ⟨⟩) (hab ⟨⟩ ⟨⟩) (hac ⟨⟩ ⟨⟩) (hbc ⟨⟩ ⟨⟩)

private theorem dependence : ObservationalDependence sig.{u, v, w} actual := by
  intro _
  exact ⟨⟨PUnit, PUnit, PUnit⟩, .zero, single, fun h =>
    Bool.noConfusion (congrArg (fun f => f.ab ⟨⟩ ⟨⟩) h)⟩

def source : Registration arena.{u, v, w} (type_of% @zero_curl_iff_gradient.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@zero_curl_iff_gradient, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zero_curl_iff_gradient.{u, v, w}) (Realization sig.{u, v, w}) Unit Unit where
  unitName := .str ``zero_curl_iff_gradient "audit"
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
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.BinaryCochains.TripartiteGradient
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body",
        "body", "body", "fn", "arg", "fn", "fn", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ZeroCurlIffGradient

end

end Reg.D5.S3.Combinatorics.BinaryCochains.TripartiteGradient
