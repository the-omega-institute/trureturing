import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.DirichletInverse.SchmidtPartitionKernels
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Arith.DirichletInverse.SchmidtPartitionKernels

open _root_.D5.S3.Arith.DirichletInverse.SchmidtPartitionKernels
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Finset PowerSeries

set_option autoImplicit false

abbrev signature : Signature where
  Params := Unit
  State := fun _ => ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def actual : Realization signature :=
  realize signature (fun _ _ input => qStar input) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law r :=
    partitionQ * rescale (-1 : ℝ) oddQ = 1 ∧
    (∀ n ≥ 3, 1 ≤ (-1 : ℝ)^n * r.readout () () n) ∧
    (∀ n, (-1 : ℝ)^n * qStar n = coeff n oddQ) ∧
    q 0 = 1 ∧ coeff 0 oddQ = 1 ∧
    (∀ n, 0 ≤ q n) ∧ (∀ n, 0 ≤ coeff n oddQ) ∧
    (∀ r : ℝ, 0 < r → r < 1 → Summable (fun n => q n * r^n)) ∧
    (∀ r : ℝ, 0 < r → r < 1 → Summable (fun n => coeff n oddQ * r^n))

private theorem zeroReadout_fails : ¬ arena.Law zeroReadout := by
  intro h
  have hb := h.2.1 3 (by decide)
  change (1 : ℝ) ≤ (-1)^3 * 0 at hb
  norm_num at hb

noncomputable def registration : Registration arena (type_of% kernel_properties) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨kernel_properties, zeroReadout, zeroReadout_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨zeroReadout, ?_, rfl, zeroReadout_fails⟩
      intro j h
      exact (h (@Subsingleton.elim Unit _ j i)).elim
    · intro i
      exact nomatch i
  dependence := by
    intro i
    refine ⟨(), (3 : ℕ), (0 : ℕ), ?_⟩
    change qStar 3 ≠ qStar 0
    have hneg := kernel_properties.2.1 3 (by decide)
    have hone := kernel_properties.2.2.1 0
    rw [kernel_properties.2.2.2.2.1] at hone
    norm_num at hneg hone
    linarith

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    kernel_properties (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.DirichletInverse.SchmidtPartitionKernels.kernel_properties.audit
  realizationName := `Reg.D5.S3.Arith.DirichletInverse.SchmidtPartitionKernels.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ input => qStar input) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.DirichletInverse.SchmidtPartitionKernels
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "fn", "arg", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.DirichletInverse.SchmidtPartitionKernels
