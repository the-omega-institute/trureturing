import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.RadicalDegree

/-! Audits of the degree law and the census: the observed value is the degree of the radical
field as a function of the address. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.RadicalDegree

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open _root_.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.RadicalDegree

noncomputable section

namespace DegreeLaw

abbrev degreeSignature : Signature.{0, 0, 0, 0, 0} :=
  signature ℕ (fun _ => List (Option (Fin 3))) (fun _ => ℕ)

def degree (t : ℕ) (w : List (Option (Fin 3))) : ℕ := Module.finrank ℚ (edgeField t w)

def actual : Realization degreeSignature :=
  realize degreeSignature (fun _ => degree) (fun e => nomatch e)

/-- The family that reports the degree zero at every address. -/
def bad : Realization degreeSignature :=
  realize degreeSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := degreeSignature
  Law r := ∀ (t : ℕ) (w : List (Option (Fin 3))),
    r.readout () t w = 2 ^ min 2 w.reduceOption.toFinset.card

theorem badFails : ¬ arena.Law bad := by
  intro h
  have h0 : 0 = 1 := h 0 []
  exact zero_ne_one h0

theorem dependence : ObservationalDependence degreeSignature actual := by
  intro _
  refine ⟨(0 : ℕ), [], [some 0], ?_⟩
  change Module.finrank ℚ (edgeField 0 []) ≠ Module.finrank ℚ (edgeField 0 [some 0])
  rw [finrank_edgeField, finrank_edgeField]
  simp [List.reduceOption]

def evidence : Registration arena (type_of% (@finrank_edgeField)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finrank_edgeField, bad, badFails⟩
  sensitivity := sensitivity arena.Law actual bad badFails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finrank_edgeField) (Realization degreeSignature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.RadicalDegree.finrank_edgeField.audit
  realizationName :=
    `Reg.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.RadicalDegree.DegreeLaw.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout :=
    some (realize degreeSignature (fun _ => degree) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.RadicalDegree
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DegreeLaw

namespace DegreeCensus

/-- One role for each of the three counts. -/
abbrev censusSignature : Signature.{0, 0, 0, 0, 0} where
  Params := Σ _ : ℕ, ℕ
  State p := Fin p.2 → Option (Fin 3)
  Role := Fin 3
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def degree (p : Σ _ : ℕ, ℕ) (w : Fin p.2 → Option (Fin 3)) : ℕ :=
  Module.finrank ℚ (edgeField p.1 (List.ofFn w))

def actual : Realization censusSignature :=
  realize censusSignature (fun _ => degree) (fun e => nomatch e)

/-- In the count number `c` the degree is replaced by the constant 0, 2 or 4. -/
def bad (c : Fin 3) : Realization censusSignature :=
  realize censusSignature
    (fun role p w => if role = c then 2 * c.val else degree p w) (fun e => nomatch e)

abbrev arena : Arena where
  signature := censusSignature
  Law r := ∀ t m : ℕ,
    Nat.card {w : Fin m → Option (Fin 3) // r.readout 0 ⟨t, m⟩ w = 1} = 1 ∧
    Nat.card {w : Fin m → Option (Fin 3) // r.readout 1 ⟨t, m⟩ w = 2} = 3 * (2 ^ m - 1) ∧
    Nat.card {w : Fin m → Option (Fin 3) // r.readout 2 ⟨t, m⟩ w = 4} =
      (2 ^ m - 1) * (2 ^ m - 2)

theorem badFails (c : Fin 3) : ¬ arena.Law (bad c) := by
  intro h
  have h0 := h 0 0
  fin_cases c
  · have h1 := h0.1
    change Nat.card {w : Fin 0 → Option (Fin 3) // 0 = 1} = 1 at h1
    have : IsEmpty {w : Fin 0 → Option (Fin 3) // 0 = 1} := ⟨fun w => zero_ne_one w.2⟩
    rw [Nat.card_of_isEmpty] at h1
    exact zero_ne_one h1
  · have h1 := h0.2.1
    change Nat.card {w : Fin 0 → Option (Fin 3) // 2 = 2} = 0 at h1
    have : Nonempty {w : Fin 0 → Option (Fin 3) // 2 = 2} := ⟨⟨Fin.elim0, rfl⟩⟩
    exact Nat.card_pos.ne' h1
  · have h1 := h0.2.2
    change Nat.card {w : Fin 0 → Option (Fin 3) // 4 = 4} = 0 at h1
    have : Nonempty {w : Fin 0 → Option (Fin 3) // 4 = 4} := ⟨⟨Fin.elim0, rfl⟩⟩
    exact Nat.card_pos.ne' h1

theorem sensitivity : Sensitivity arena actual := by
  refine ⟨fun c => ⟨bad c, fun j hj => ?_, funext fun e => (nomatch e), badFails c⟩,
    fun e => nomatch e⟩
  funext p w
  simp [actual, bad, realize, hj]

theorem dependence : ObservationalDependence censusSignature actual := by
  intro _
  refine ⟨⟨0, 1⟩, fun _ => none, fun _ => some 0, ?_⟩
  change Module.finrank ℚ (edgeField 0 (List.ofFn fun _ : Fin 1 => none)) ≠
    Module.finrank ℚ (edgeField 0 (List.ofFn fun _ : Fin 1 => some 0))
  rw [finrank_edgeField, finrank_edgeField]
  simp [List.reduceOption]

def evidence : Registration arena (type_of% (@degree_census)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@degree_census, bad 0, badFails 0⟩
  sensitivity := sensitivity
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@degree_census) (Realization censusSignature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.RadicalDegree.degree_census.audit
  realizationName :=
    `Reg.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.RadicalDegree.DegreeCensus.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout :=
    some (realize censusSignature (fun _ => degree) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.RadicalDegree
    definition := none
    coordinates := #[0, 1]
    readouts := #[
      { path := #["body", "body", "fn", "arg", "fn", "arg", "arg", "arg", "body", "fn", "arg"]
        stateBinder := 2
        functionOperand := false
        stateOperand := none
        booleanPredicate := false },
      { path := #["body", "body", "arg", "fn", "arg", "fn", "arg", "arg", "arg", "body", "fn",
          "arg"]
        stateBinder := 2
        functionOperand := false
        stateOperand := none
        booleanPredicate := false },
      { path := #["body", "body", "arg", "arg", "fn", "arg", "arg", "arg", "body", "fn", "arg"]
        stateBinder := 2
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DegreeCensus

end
end Reg.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.RadicalDegree
