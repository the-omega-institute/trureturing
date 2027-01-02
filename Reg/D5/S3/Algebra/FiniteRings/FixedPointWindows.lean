import D5.S3.Algebra.FiniteRings.FixedPointWindows
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod

/-! Source audit for the window count. -/

set_option autoImplicit false

namespace Reg.D5.S3.Algebra.FiniteRings.FixedPointWindows

open _root_.D5.S3.Algebra.AxiswiseAffineIdempotents (act)
open _root_.D5.S3.Algebra.FiniteRings.FixedPointWindows
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u v

noncomputable section

private abbrev Point := ULift.{u} Unit
private abbrev Binary := ULift.{v} (ZMod 2)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

set_option linter.checkUnivs false in
private abbrev windowSignature := signature (Σ _ : Type u, Type v)
  (fun p => Set (p.1 → p.2)) (fun p => Set (p.1 → p.2))

private def windowActual : Realization windowSignature.{u,v} :=
  realize _ (fun _ _ W => W) (fun e => nomatch e)

private def windowRejected : Realization windowSignature.{u,v} :=
  realize _ (fun _ _ _ => ∅) (fun e => nomatch e)

/-- The shadows are taken from the observed window. -/
private abbrev windowArena : Arena where
  signature := windowSignature.{u,v}
  Law r := ∀ {I : Type u} {K : Type v} [Field K] [Fintype I] [Fintype K] (W : Set (I → K)),
    Nat.card {P : I → K × K // ∃ x ∈ W, act P x = x} =
      ∑ J : Finset I, (Fintype.card K - 1) ^ J.card *
        (J.restrict '' (r.readout () ⟨I, K⟩ W)).ncard

private theorem window_depends :
    ObservationalDependence windowSignature.{u,v} windowActual.{u,v} := by
  intro _
  refine ⟨⟨Point.{u}, Binary.{v}⟩, ∅, Set.univ, ?_⟩
  exact Set.empty_ne_univ

/-- The identity fixes every point, so the empty window gives the wrong count. -/
private theorem window_rejected : ¬ windowArena.{u,v}.Law windowRejected.{u,v} := by
  intro h
  have bad := h (Set.univ : Set (Point.{u} → Binary.{v}))
  simp only [windowRejected, realize, Set.image_empty, Set.ncard_empty, mul_zero,
    Finset.sum_const_zero] at bad
  rcases Nat.card_eq_zero.mp bad with empty | infinite
  · exact empty.false ⟨fun _ => (1, 0), 0, trivial, by funext i; simp [act]⟩
  · exact infinite.not_finite inferInstance

def windowSource.{U,V} : Registration windowArena.{U,V}
    (type_of% @card_fixedPoint_in_window.{U,V}) where
  actual := windowActual
  bridge := Iff.rfl
  variation := ⟨@card_fixedPoint_in_window.{U,V}, windowRejected, window_rejected⟩
  sensitivity := sensitivity windowArena.Law windowActual windowRejected window_rejected
  dependence := window_depends

def windowAudit.{U,V} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_fixedPoint_in_window.{U,V}) (Realization windowSignature.{U,V}) Unit Unit where
  unitName := .str ``card_fixedPoint_in_window "audit"
  realizationName := ``windowSource
  realizationSource := none
  generated := false
  arena := .source ⟨windowArena.{U,V}⟩
  objectArena := .source ⟨windowArena.{U,V}⟩
  catalog := .anonymous
  localNames := false
  realization := .source windowArena.{U,V} ⟨windowSource.{U,V}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize windowSignature.{U,V} (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.FiniteRings.FixedPointWindows
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Algebra.FiniteRings.FixedPointWindows
