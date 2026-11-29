import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Hilbert.NymanJumpEnergyGram
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The complete jump energy is the readout of the finite Gram identity. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.BalazardReciprocalCells
open _root_.D5.S3.Observer.Hilbert.NymanJumpEnergyGram
open LeanInformationAudit
open scoped BigOperators

namespace Reg.D5.S3.Observer.Hilbert.NymanJumpEnergyGram

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun N => EuclideanSpace ℂ (Fin N)) (fun _ => ℝ)

private def gramForm (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) : ℝ :=
  (Real.pi ^ 2 / 6) * ∑ i : Fin N, ∑ j : Fin N,
    ((starRingEnd ℂ) (c i) * c j).re / (Nat.lcm (i.val + 1) (j.val + 1) : ℝ) ^ 2

def actual : Realization signature :=
  realize signature (fun _ N c => ∑' m : ℕ, ‖jumpReadout N c (m + 1)‖ ^ 2)
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ N c, R.readout () N c = gramForm N c

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := h 0 0
  change (-1 : ℝ) = gramForm 0 0 at hzero
  norm_num [gramForm] at hzero

private theorem observed_difference : ObservationalDependence signature actual := by
  intro u
  have hu : u = () := Subsingleton.elim _ _
  subst u
  let one : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ => 1)
  refine ⟨1, 0, one, ?_⟩
  change (∑' m : ℕ, ‖jumpReadout 1 (0 : EuclideanSpace ℂ (Fin 1)) (m + 1)‖ ^ 2) ≠
    ∑' m : ℕ, ‖jumpReadout 1 one (m + 1)‖ ^ 2
  rw [jump_energy_eq_gram, jump_energy_eq_gram]
  simp [Fin.sum_univ_one, one]
  positivity

def family : Registration arena (type_of% @jump_energy_eq_gram) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨jump_energy_eq_gram, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := observed_difference

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@jump_energy_eq_gram) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanJumpEnergyGram.jump_energy_eq_gram.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanJumpEnergyGram.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some actual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanJumpEnergyGram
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

end Reg.D5.S3.Observer.Hilbert.NymanJumpEnergyGram
