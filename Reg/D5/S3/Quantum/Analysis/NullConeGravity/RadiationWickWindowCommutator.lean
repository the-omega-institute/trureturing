import D5.S3.Quantum.Analysis.NullConeGravity.RadiationWickWindowCommutator
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Registration for the dependence of the vacuum-to-pair entry on the radiation coefficient. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.RadiationWickWindowCommutator
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.RadiationWickWindowCommutator

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℂ)
    (fun _ => ℝ → ℝ → ℂ → ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ d => pairEntry d) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let readout : ℂ → ℝ → ℝ → ℂ → ℂ := R.readout () ()
    ∀ (d : ℂ) (a c : ℝ) (b : ℂ),
      readout d a c b = 2 * ((a : ℂ) * d - (c : ℂ) * b) ∧
      (∀ (n m n' m' : ℕ), 1 ≤ m → 1 ≤ m' → m^2 ≤ n → m'^2 ≤ n' →
        squaredFrequency n m = squaredFrequency n' m' → n = n' ∧ m = m') ∧
      (∀ l : ℕ, Function.Injective (sample l) ∧
        (Finset.univ.image (sample l)).card = l^3 ∧
        ∀ ij, sample l ij < (2*l^2)^2)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hbad := (h 1 1 0 0).1
  change (0 : ℂ) = 2 * (((1 : ℝ) : ℂ) * 1 - ((0 : ℝ) : ℂ) * 0) at hbad
  norm_num at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro heq
  have hscalar : pairEntry 0 1 0 0 = pairEntry 1 1 0 0 :=
    congrFun (congrFun (congrFun heq 1) 0) 0
  rw [(radiation_wick_window_commutator 0 1 0 0).1,
    (radiation_wick_window_commutator 1 1 0 0).1] at hscalar
  norm_num at hscalar

def source : Registration arena (type_of% @radiation_wick_window_commutator) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@radiation_wick_window_commutator, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@radiation_wick_window_commutator) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``radiation_wick_window_commutator "__information_unit"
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
  readout := some (realize signature
    (fun _ _ d => pairEntry d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.RadiationWickWindowCommutator
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.RadiationWickWindowCommutator
