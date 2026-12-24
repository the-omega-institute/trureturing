import D5.S3.Analytic.WalshVarianceTradeoff
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Read out the attainable weighted Walsh score at a given budget scale. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.WalshVarianceTradeoff
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Analytic.WalshVarianceTradeoff

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ mass => (8 / 9) * mass) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def scoreLaw (R : Realization signature) : Prop :=
  ∀ mass : ℝ, 0 ≤ mass →
    let bound := R.readout () () mass
    (∀ {ι : Type} [Fintype ι] (w u y z v : ι → ℝ),
      (∀ i, 0 ≤ w i) →
      (∀ i, (u i) ^ 2 + (y i) ^ 2 + (z i) ^ 2 + (v i) ^ 2 ≤ 1) →
      (∑ i, w i * (v i) ^ 2) ≤ mass / 12 →
      (∑ i, w i * ((y i) ^ 2 + (z i) ^ 2)) ≤ mass / 6 →
      (∑ i, w i * score (u i) (y i) (z i) (v i)) ≤ bound) ∧
    (∃ w u y z v : ℝ, w = mass ∧ 0 ≤ w ∧ u ^ 2 + y ^ 2 + z ^ 2 + v ^ 2 = 1 ∧
      w * v ^ 2 = mass / 12 ∧ w * (y ^ 2 + z ^ 2) = mass / 6 ∧
      w * score u y z v = bound)

private abbrev arena : Arena := ⟨signature, scoreLaw⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨w, u, y, z, v, hw, _, hunit, hv, hyz, heq⟩ :=
    (sharp_walsh_variance 1 (by norm_num)).2
  have h := (law 1 (by norm_num)).1
    (ι := Unit) (fun _ => w) (fun _ => u) (fun _ => y) (fun _ => z) (fun _ => v)
    (by intro; rw [hw]; norm_num) (fun _ => hunit.le)
    (by simpa using hv.le) (by simpa using hyz.le)
  have hle : w * score u y z v ≤ 0 := by simpa [erased, realize] using h
  change w * score u y z v = (8 / 9) * 1 at heq
  linarith only [hle, heq]

def source : Registration arena (type_of% @sharp_walsh_variance) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_walsh_variance, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change (8 / 9 : ℝ) * 0 ≠ (8 / 9) * 1
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_walsh_variance) (Realization signature) Unit Unit where
  unitName := `WalshVarianceTradeoff.sharp_walsh_variance.__information_unit
  realizationName := `Reg.D5.S3.Analytic.WalshVarianceTradeoff.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ mass => (8 / 9) * mass) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.WalshVarianceTradeoff
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.WalshVarianceTradeoff
