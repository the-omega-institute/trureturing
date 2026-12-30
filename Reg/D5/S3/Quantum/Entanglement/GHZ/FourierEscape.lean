import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Entanglement.GHZ.FourierEscape
import Reg.Support.SingleDependentReadout

/-! Sensitivity of the two escape laws to the number of competing frequencies. -/

namespace Reg.D5.S3.Quantum.Entanglement.GHZ.FourierEscape
open _root_.D5.S3.Quantum.Entanglement.GHZ.FourierEscape
open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
attribute [local instance] Catalog.indexDecidableEq
set_option autoImplicit false
noncomputable section
universe v w

/-- Number of alternative frequencies within one sector. -/
abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ d => d - 1) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 2, 3, ?_⟩
  change (2 : ℕ) - 1 ≠ 3 - 1
  omega

namespace Boundary
abbrev lawArena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ {m d : ℕ} [NeZero d] (_ : 2 ≤ m) (_ : 2 ≤ d)
    (C : Catalog.{0, v, w} (_root_.D5.S3.Quantum.Entanglement.GHZ.FourierEscape.arena m d))
    (S : Finset C.Index)
    (_ : ∀ x y : Label m d, deletions x = deletions y → C.indistinguishable S x y),
    d ^ (m + 1) * (d - 1) ≤ C.escapeNumerator S ∧
    (0 : ℚ) < ((R.readout () () d : ℕ) : ℚ) / ((d ^ (m + 1) - 1 : ℕ) : ℚ) ∧
    ((d - 1 : ℕ) : ℚ) / ((d ^ (m + 1) - 1 : ℕ) : ℚ) ≤ C.escapeRate S ∧
    (C.escapeNumerator S = d ^ (m + 1) * (d - 1) ↔
      ∀ x y : Label m d, C.indistinguishable S x y → x.1 = y.1) ∧
    (C.escapeNumerator S = d ^ (m + 1) * (d - 1) → ∀ i : C.Index,
      C.escapeNumerator (insert i S) = 0 ↔
        ∀ (r : Fin m → ZMod d) (a b : ZMod d),
          (C.theoremAt i).primitives.agrees (r, a) (r, b) → a = b)

private theorem rejected_law : ¬ lawArena.{v, w}.Law rejected := by
  intro h
  let C : Catalog.{0, v, w} (_root_.D5.S3.Quantum.Entanglement.GHZ.FourierEscape.arena 2 2) :=
    ⟨ULift.{w} Empty, inferInstance, inferInstance, fun i => nomatch i.down⟩
  have hf := (h (m := 2) (d := 2) le_rfl le_rfl C ∅ (by
    intro x y _
    apply (C.indistinguishable_iff_forall ∅ x y).mpr
    simp)).2.1
  change (0 : ℚ) < ((0 : ℕ) : ℚ) / (((2 : ℕ) ^ (2 + 1) - 1 : ℕ) : ℚ) at hf
  simp at hf

def source_registration : Registration lawArena (type_of% @marginal_boundary) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@marginal_boundary, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    lawArena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@marginal_boundary) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.GHZ.FourierEscape.Boundary.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Entanglement.GHZ.FourierEscape.Boundary.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨lawArena⟩
  objectArena := .source ⟨lawArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lawArena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => d - 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.GHZ.FourierEscape
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end Boundary

namespace Completion
abbrev lawArena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ {m d : ℕ} [NeZero d] (hm : 2 ≤ m) (hd : 2 ≤ d),
    let C := experiment m d hm hd
    C.escapeNumerator (C.without true) = d ^ (m + 1) * R.readout () () d ∧
    C.escapeRate (C.without true) = ((d - 1 : ℕ) : ℚ) / ((d ^ (m + 1) - 1 : ℕ) : ℚ) ∧
    C.escapeRate C.fullIndexSet = 0 ∧
    C.uniqueCaptureCount true = d ^ (m + 1) * (d - 1) ∧
    C.uniqueCaptureCount false = d ^ (m + 1) * (d ^ m - 1) ∧
    CatalogIrredundant C

private theorem rejected_law : ¬ lawArena.Law rejected := by
  intro h
  have hf := (h (m := 2) (d := 2) le_rfl le_rfl).1
  have ht := (shift_completion (m := 2) (d := 2) le_rfl le_rfl).1
  have contra := ht.symm.trans hf
  change (2 : ℕ) ^ (2 + 1) * (2 - 1) = 2 ^ (2 + 1) * 0 at contra
  norm_num at contra

def source_registration : Registration lawArena (type_of% @shift_completion) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@shift_completion, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    lawArena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shift_completion) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.GHZ.FourierEscape.Completion.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Entanglement.GHZ.FourierEscape.Completion.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨lawArena⟩
  objectArena := .source ⟨lawArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lawArena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => d - 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.GHZ.FourierEscape
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end Completion

end
end Reg.D5.S3.Quantum.Entanglement.GHZ.FourierEscape
