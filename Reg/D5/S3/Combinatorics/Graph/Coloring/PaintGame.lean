import D5.S3.Combinatorics.Graph.Coloring.PaintGame
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.PaintGame

open _root_.D5.S3.Combinatorics.Graph.Coloring.PaintGame
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ k => k + 2) (fun e => nomatch e)

private theorem paintable_one_zero : SikoraPaintable 1 0 := by
  apply winning_of_card_le_tokens
  intro v _
  change (Finset.univ : Finset (Vertex (sikoraParts 1 0))).card ≤ 2
  decide

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro ⟨⟩
  exact ⟨(), 0, 1, by decide⟩

namespace ChromaticLower

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 3) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (m k n : ℕ), 0 < m → Paintable (sikoraParts m k) n →
    R.readout () () k ≤ n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have impossible : 3 ≤ 2 := h 1 0 2 (by decide) paintable_one_zero
  omega

def sourceRegistration : Registration arena (type_of% @sikora_chromatic_lower) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sikora_chromatic_lower, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@sikora_chromatic_lower) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.PaintGame.sikora_chromatic_lower.informationUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.PaintGame.ChromaticLower.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => k + 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.PaintGame
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end ChromaticLower

namespace PaintNumberEquality

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (m k : ℕ), 0 < m →
    (SikoraPaintable m k ↔ paintNumber (sikoraParts m k) = R.readout () () k)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz : paintNumber (sikoraParts 1 0) = 0 :=
    (h 1 0 (by decide)).mp paintable_one_zero
  have hpos : 2 ≤ paintNumber (sikoraParts 1 0) :=
    sikora_chromatic_lower 1 0 _ (by decide) (paintable_iff_paintNumber_le.mpr le_rfl)
  omega

def sourceRegistration : Registration arena (type_of% @sikora_paintable_iff_paintNumber_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sikora_paintable_iff_paintNumber_eq, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@sikora_paintable_iff_paintNumber_eq) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.PaintGame.sikora_paintable_iff_paintNumber_eq.informationUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.PaintGame.PaintNumberEquality.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => k + 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.PaintGame
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end PaintNumberEquality


private theorem paintable_singleton : Paintable (fun _ : Fin 1 => 1) 1 := by
  apply winning_of_card_le_tokens
  intro v _
  change (Finset.univ : Finset (Vertex (fun _ : Fin 1 => 1))).card ≤ 1
  decide

private abbrev partCountSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private theorem partCount_dependence :
    ObservationalDependence partCountSignature
      (realize partCountSignature (fun _ _ r => r) (fun e => nomatch e)) := by
  intro ⟨⟩
  exact ⟨(), 1, 2, by decide⟩

private abbrev paintNumberSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun r => Fin r → ℕ) (fun _ => ℕ)

private theorem paintNumber_dependence :
    ObservationalDependence paintNumberSignature
      (realize paintNumberSignature (fun _ _ a => paintNumber a) (fun e => nomatch e)) := by
  intro ⟨⟩
  refine ⟨1, (fun _ => 0), (fun _ => 1), ?_⟩
  change paintNumber (fun _ : Fin 1 => 0) ≠ paintNumber (fun _ : Fin 1 => 1)
  have emptyPaint : Paintable (fun _ : Fin 1 => 0) 0 := by
    apply winning_empty
    decide
  have zero := paintable_iff_paintNumber_le.mp emptyPaint
  have one : 1 ≤ paintNumber (fun _ : Fin 1 => 1) :=
    parts_le_of_paintable (fun _ => by decide) (paintable_iff_paintNumber_le.mpr le_rfl)
  omega

namespace MultipartiteLower

private def actual : Realization partCountSignature :=
  realize partCountSignature (fun _ _ r => r) (fun e => nomatch e)

private def rejected : Realization partCountSignature :=
  realize partCountSignature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := partCountSignature
  Law R := ∀ {r : ℕ} {a : Fin r → ℕ}, (∀ i, 0 < a i) → ∀ {n : ℕ},
    Paintable a n → R.readout () () r ≤ n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have impossible : 2 ≤ 1 := h (a := fun _ : Fin 1 => 1) (fun _ => by decide)
    paintable_singleton
  omega

def sourceRegistration : Registration arena (type_of% @parts_le_of_paintable) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@parts_le_of_paintable, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := partCount_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@parts_le_of_paintable) (Realization partCountSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.PaintGame.parts_le_of_paintable.informationUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.PaintGame.MultipartiteLower.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize partCountSignature (fun _ _ r => r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.PaintGame
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end MultipartiteLower

namespace PaintNumberBound

private noncomputable def actual : Realization paintNumberSignature :=
  realize paintNumberSignature (fun _ _ a => paintNumber a) (fun e => nomatch e)

private def rejected : Realization paintNumberSignature :=
  realize paintNumberSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := paintNumberSignature
  Law R := ∀ {r : ℕ} {a : Fin r → ℕ} {n : ℕ}, Paintable a n ↔ R.readout () r a ≤ n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have win := (h (a := fun _ : Fin 1 => 1) (n := 0)).mpr (by decide)
  have impossible : 1 ≤ 0 := parts_le_of_paintable (fun _ => by decide) win
  omega

noncomputable def sourceRegistration : Registration arena (type_of% @paintable_iff_paintNumber_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@paintable_iff_paintNumber_le, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := paintNumber_dependence

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@paintable_iff_paintNumber_le) (Realization paintNumberSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.PaintGame.paintable_iff_paintNumber_le.informationUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.PaintGame.PaintNumberBound.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize paintNumberSignature (fun _ _ a => paintNumber a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.PaintGame
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end PaintNumberBound

end Reg.D5.S3.Combinatorics.Graph.Coloring.PaintGame
