import D5.S3.Quantum.AURICOmega.Hurwitz.ReducedWordPop
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the product of a word in the statements on popping the last letter
of a reduced quaternion word. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.AURICOmega.Hurwitz.ReducedWordPop

open _root_.D5.S3.Quantum.AURICOmega.Hurwitz.ReducedWordPop
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega.Hurwitz (Generator)
open Omega.Hurwitz.FreeGroup (Word IsReduced five)
open Omega.Computability.QuaternionStack (stack pop snoc)
open Omega.Computability.QuaternionFractran (Step Enabled)
open Omega.Geometry.BargmannGram (Quad4)

noncomputable section

private abbrev single : Word := .cons .iPos .nil

private theorem empty_blocked (g : Generator) (q : Quad4) : ¬ Step (stack .nil) (pop g) five q := by
  intro h
  obtain ⟨rest, same, _⟩ := (pop_iff_last_letter .nil trivial g q).mp h
  cases rest with
  | nil => exact nomatch same
  | cons => exact nomatch same

namespace LastLetter

private abbrev sig : Signature :=
  signature Unit (fun _ => Word) (fun _ => Quad4)

private def actual : Realization sig :=
  realize sig (fun _ _ w => stack w) (fun e => nomatch e)

/-- Every product is replaced by the product of the empty word. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => stack .nil) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (w : Word) (_ : IsReduced w) (g : Generator) (q : Quad4),
    Step (R.readout () () w) (pop g) five q ↔ ∃ rest, w = snoc rest g ∧ q = stack rest

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  empty_blocked .iPos _ ((h single ⟨trivial, trivial⟩ .iPos (stack .nil)).mpr ⟨.nil, rfl, rfl⟩)

private theorem dependence : ObservationalDependence sig actual :=
  fun () => ⟨(), .nil, single, fun h => absurd (congrArg Quad4.x h) (by decide)⟩

def source : Registration arena (type_of% @pop_iff_last_letter) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pop_iff_last_letter, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pop_iff_last_letter) (Realization sig) Unit Unit where
  unitName := .str ``pop_iff_last_letter "audit"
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
  readout := some (realize sig (fun _ _ w => stack w)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Hurwitz.ReducedWordPop
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LastLetter

namespace UniqueGate

private abbrev sig : Signature :=
  signature Unit (fun _ => Word) (fun _ => Quad4)

private def actual : Realization sig :=
  realize sig (fun _ _ w => stack w) (fun e => nomatch e)

/-- Every product is replaced by the product of the empty word. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => stack .nil) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (w : Word) (_ : IsReduced w) (_ : ¬ w = .nil),
    ∃ g, Enabled (R.readout () () w) (pop g) five ∧ ∀ h, Enabled (stack w) (pop h) five → h = g

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨g, ⟨q, fires⟩, _⟩ := h single ⟨trivial, trivial⟩ (fun e => nomatch e)
  exact empty_blocked g q fires

private theorem dependence : ObservationalDependence sig actual :=
  fun () => ⟨(), .nil, single, fun h => absurd (congrArg Quad4.x h) (by decide)⟩

def source : Registration arena (type_of% @exactly_one_pop_enabled) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exactly_one_pop_enabled, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exactly_one_pop_enabled) (Realization sig) Unit Unit where
  unitName := .str ``exactly_one_pop_enabled "audit"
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
  readout := some (realize sig (fun _ _ w => stack w)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Hurwitz.ReducedWordPop
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UniqueGate

end

end Reg.D5.S3.Quantum.AURICOmega.Hurwitz.ReducedWordPop
