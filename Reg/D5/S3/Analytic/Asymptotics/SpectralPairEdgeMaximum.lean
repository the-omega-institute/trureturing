import D5.S3.Analytic.Asymptotics.SpectralPairEdgeMaximum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Absolute value is the pair-distance readout in the kernel envelope. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.SpectralPairEdgeMaximum
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

namespace Reg.D5.S3.Analytic.Asymptotics.SpectralPairEdgeMaximum

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => |x|) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private def pairLaw (R : Realization signature) : Prop :=
  ∀ K : ℝ → ℝ, K 0 = 0 → 0 ≤ K 1 →
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → K z ≤ z * K 1) →
    let magnitude := fun z : ℝ => R.readout () () z
    (∀ {ι : Type u} [Fintype ι] (w x : ι → ℝ),
      (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
      let value := ∑ i, ∑ j, w i * w j * K (magnitude (x i - x j))
      let mean := ∑ i, w i * x i
      value ≤ 2 * mean * (1 - mean) * K 1 ∧ value ≤ K 1 / 2 ∧
        (0 < K 1 → (value = K 1 / 2 ↔
          (∑ i, w i * x i = 1 / 2) ∧ (∀ i, 0 < w i → x i = 0 ∨ x i = 1)))) ∧
    (∑ i : Fin 2, ∑ j : Fin 2,
      (1/2 : ℝ) * (1/2 : ℝ) * K (magnitude ((i.val : ℝ) - j.val))) = K 1 / 2

private abbrev arena : Arena := ⟨signature, pairLaw.{u}⟩

private theorem erased_fails : ¬ (arena.{u}).Law erased := by
  intro law
  let w : ULift.{u} (Fin 1) → ℝ := fun _ => 1
  let x : ULift.{u} (Fin 1) → ℝ := fun _ => 0
  have h := ((law (fun x => x) rfl zero_le_one (by simp)).1 w x (by simp [w])
    (by simp [w]) (by simp [x])).1
  norm_num [erased, realize, w, x] at h

def source : Registration arena.{u} (type_of% @spectral_pair_edge_maximum.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spectral_pair_edge_maximum.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change |(0 : ℝ)| ≠ |(1 : ℝ)|
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@spectral_pair_edge_maximum.{u}) (Realization signature) Unit Unit where
  unitName := `SpectralPairEdgeMaximum.spectral_pair_edge_maximum.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Asymptotics.SpectralPairEdgeMaximum.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => |x|) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Asymptotics.SpectralPairEdgeMaximum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "value", "body"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Asymptotics.SpectralPairEdgeMaximum
