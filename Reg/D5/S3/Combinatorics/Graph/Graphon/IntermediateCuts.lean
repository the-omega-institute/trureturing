import D5.S3.Combinatorics.Graph.Graphon.IntermediateCuts
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped unitInterval ProbabilityTheory
open _root_.D5.S3.Combinatorics.Graph.Graphon
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Reg.Support.UniverseSingleReadout (signature sensitivity)

namespace Reg.D5.S3.Combinatorics.Graph.Graphon.IntermediateCuts

noncomputable section

universe u

private abbrev sig := signature Unit (fun _ => I) (fun _ => I)

private def actual : Realization sig :=
  realize sig (fun _ _ p => p) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {S : Type u} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] {f : S → Prop} (_hf : Measurable f)
    (p : I) (_h : μ.real {s | f s} = (p : ℝ)),
    μ.map f = bernoulliMeasure True False (R.readout () () p)

private theorem bad : ¬ arena.{u}.Law rejected := by
  intro H
  let S := ULift.{u} Unit
  let : MeasurableSpace S := ⊤
  let μ := Measure.dirac (ULift.up () : S)
  let f (_ : S) := True
  have h := H (μ := μ) (f := f) measurable_const 1 (by simp [f])
  have hmass := congrArg (fun ν : Measure Prop => ν {True}) h
  norm_num [rejected, realize, μ, f, Measure.map_dirac' measurable_const] at hmass

def source : Registration arena.{u} (type_of% @map_prop_eq_bernoulli.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@map_prop_eq_bernoulli.{u}, rejected, bad.{u}⟩
  sensitivity := sensitivity arena.{u}.Law actual rejected bad.{u}
  dependence := by
    intro _
    exact ⟨(), 0, 1, zero_ne_one⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@map_prop_eq_bernoulli.{u}) (Realization sig) Unit Unit where
  unitName := .str ``map_prop_eq_bernoulli "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ p => p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Graphon.IntermediateCuts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Graphon.IntermediateCuts
