import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Hilbert.DarsesProbabilisticNymanBeurling

/-! Dependent readout of the squared distance in the Darses Gram ratio. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Observer.Hilbert.DarsesProbabilisticNymanBeurling

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.DarsesProbabilisticNymanBeurling
  (A B squaredDistance A_div_B)
open _root_.D5.S3.Observer.Hilbert.DarsesSupportedTargets (RealCarrier V q q_mem_shell)
open LeanInformationAudit

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => RealCarrier) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ j f => squaredDistance f j) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (f : RealCarrier) (j : ℕ), A f j / B j = R.readout () j f

private theorem squaredDistance_zero (j : ℕ) : squaredDistance 0 j = 0 := by
  have hzero : (0 : RealCarrier) ∈ (V j : Set RealCarrier) := (V j).zero_mem
  simp [squaredDistance, Metric.infDist_zero_of_mem hzero]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero : A (0 : RealCarrier) 1 / B 1 = 1 := h 0 1
  rw [A_div_B, squaredDistance_zero] at hzero
  exact zero_ne_one hzero

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, q, 0, ?_⟩
  change squaredDistance q 1 ≠ squaredDistance 0 1
  have hclosed : IsClosed (V 1 : Set RealCarrier) := (V 1).closed_of_finiteDimensional
  have hdist : 0 < Metric.infDist q (V 1 : Set RealCarrier) :=
    (hclosed.notMem_iff_infDist_pos ⟨0, (V 1).zero_mem⟩).mp q_mem_shell.2
  rw [squaredDistance_zero]
  exact ne_of_gt (show 0 < squaredDistance q 1 from pow_pos hdist 2)

def family : Registration arena (type_of% @A_div_B) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨A_div_B, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@A_div_B) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.DarsesProbabilisticNymanBeurling.A_div_B.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.DarsesProbabilisticNymanBeurling.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ j f => squaredDistance f j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.DarsesProbabilisticNymanBeurling
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      -- Abstract the whole target `f` in the scalar RHS at fixed `j`.
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Hilbert.DarsesProbabilisticNymanBeurling
