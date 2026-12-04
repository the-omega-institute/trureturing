import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Weil.ZetaGamma.ShiftFiberPoincareInequality
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the energy readout on a finite complex path. -/

namespace Reg.D5.S3.Weil.ZetaGamma.ShiftFiberPoincareInequality

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.ZetaGamma.ShiftFiberPoincareInequality

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ => Complex.normSq) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law reading := ∀ (N : ℕ) (_hN : 1 ≤ N) (c : Fin N → ℂ),
    4 * Real.sin (Real.pi / (2 * (N + 1 : ℝ))) ^ 2 *
        (∑ i : Fin N, Complex.normSq (c i)) ≤
      ∑ j : Fin (N + 1), reading.readout () ()
        ((if hj : j.val < N then c ⟨j.val, hj⟩ else 0) -
          (if hj : 0 < j.val then
            c ⟨j.val - 1, lt_of_lt_of_le (Nat.sub_lt (by omega) (by omega)) (by omega)⟩
          else 0))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h 1 (by decide) (fun _ => 1)
  change _ ≤ ∑ _ : Fin 2, (0 : ℝ) at hbad
  norm_num [Real.sin_pi_div_four] at hbad <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change Complex.normSq 0 ≠ Complex.normSq 1
  simp

def energySource : Registration arena (type_of% finite_complex_path_gap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨finite_complex_path_gap, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def energyRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      finite_complex_path_gap (Realization signature) Unit Unit where
  unitName := `ShiftFiberPoincareInequality.finiteComplexPathGap.audit
  realizationName := `Reg.D5.S3.Weil.ZetaGamma.ShiftFiberPoincareInequality.energySource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨energySource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => Complex.normSq) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaGamma.ShiftFiberPoincareInequality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Weil.ZetaGamma.ShiftFiberPoincareInequality
