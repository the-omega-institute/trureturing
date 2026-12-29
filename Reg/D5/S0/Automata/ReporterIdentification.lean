import D5.S0.Automata.ReporterIdentification
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Automata.ReporterIdentification

open _root_.D5.S0.Automata.PeriodicReport
open _root_.D5.S0.Automata.ReporterIdentification
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace AdaptiveIffPresetAndUnary

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => Word) (fun _ => Word)

private def actual : Realization signature :=
  realize signature (fun _ _ w => w) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), ([] : Word), [false], ?_⟩
  change ([] : Word) ≠ [false]
  simp

/-- Observe only the occurrence of `w` in the second membership
    test of the unary-tail criterion. -/
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {Y : Type} (q : ℕ) (_hq : 0 < q)
    (w : Word) (A : ℕ → Y) (blank : Y)
    (_hp : ∀ n, A (n + q) = A n)
    (_ha : ∃ n, A n ≠ blank),
    (Adaptive w A blank ↔ Preset w A blank) ∧
      (Preset w A blank ↔
        ¬ (true ∈ w.tail ∧ false ∈ (R.readout () () w).tail))

/-- The tail of 010 contains both letters. Erasing the selected
    occurrence makes the unary criterion hold, contradicting the
    actual characterization for the constant active table. -/
private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hactual :=
    @adaptive_iff_preset_and_unary Bool 1 Nat.one_pos
      [false, true, false] (fun _ => true) false
      (fun _ => rfl) ⟨0, by decide⟩
  have herased :=
    @h Bool 1 Nat.one_pos
      [false, true, false] (fun _ => true) false
      (fun _ => rfl) ⟨0, by decide⟩
  have hpreset :
      Preset [false, true, false] (fun _ => true) false := by
    apply herased.2.mpr
    change ¬ (true ∈ [true, false] ∧ false ∈ ([] : Word))
    simp
  exact (hactual.2.mp hpreset) ⟨by simp, by simp⟩

def sourceRegistration :
    Registration arena (type_of% @adaptive_iff_preset_and_unary) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@adaptive_iff_preset_and_unary, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@adaptive_iff_preset_and_unary) (Realization signature) Unit Unit where
  unitName := .str ``adaptive_iff_preset_and_unary "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ _ w => w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Automata.ReporterIdentification
    definition := none
    coordinates := #[]
    readouts := #[{
      -- Binders: Y, q, hq, w, A, blank, hp, ha.
      -- And.right → Iff.right → Not → And.right →
      -- Membership.mem container → List.tail argument.
      path := #["body", "body", "body", "body",
        "body", "body", "body", "body",
        "arg", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AdaptiveIffPresetAndUnary

end Reg.D5.S0.Automata.ReporterIdentification
