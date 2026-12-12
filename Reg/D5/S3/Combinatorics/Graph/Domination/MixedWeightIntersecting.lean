import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Domination.MixedWeightIntersecting
import Reg.Support.SingleDependentReadout

open D5.S3.Combinatorics.Graph.Domination.MixedWeightIntersecting
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Classical

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Domination.MixedWeightIntersecting

noncomputable section

private abbrev Parameters : Type := Σ k : ℕ, Σ _c : ℝ, Fin k → ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters
    (fun p => Finset (Finset (Fin p.1))) (fun _ => ℝ)

private def arena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ), 2 ≤ k → ∀ (c : ℝ) (t : Fin k → ℝ),
    0 < c → (∀ j : Fin k, 0 < t j) →
    (∃ j : Fin k, t j < 1) → (∃ j : Fin k, 1 < t j) →
    ∃ h : (maximalFamilies k).Nonempty,
      independentDomination c t h = mixedValue c t ∧
      ∀ ell : Fin k, ell ∈ low t →
        MaximalIntersecting (minimizingFamily t ell) ∧
        R.readout () ⟨k, c, t⟩ (minimizingFamily t ell) = mixedValue c t

private def actual : Realization signature :=
  realize signature (fun _ p F => familyWeight p.2.1 p.2.2 F) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ p F => familyWeight p.2.1 p.2.2 F + 1) (fun e => nomatch e)

private def sampleWeights (j : Fin 2) : ℝ := if j = 0 then 1 / 2 else 2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have hk : 2 ≤ (2 : ℕ) := le_rfl
  have hc : (0 : ℝ) < 1 := zero_lt_one
  have ht (j : Fin 2) : 0 < sampleWeights j := by
    unfold sampleWeights
    split <;> norm_num
  have hzero : sampleWeights 0 < 1 := by norm_num [sampleWeights]
  have hhigh : ∃ j : Fin 2, 1 < sampleWeights j := by
    refine ⟨1, ?_⟩
    have hne : (1 : Fin 2) ≠ 0 := by decide
    norm_num [sampleWeights, hne]
  have hell : (0 : Fin 2) ∈ low sampleWeights := by
    simp [low, ground, hzero]
  obtain ⟨_, _, actualAttains⟩ :=
    result 2 hk 1 sampleWeights hc ht ⟨0, hzero⟩ hhigh
  obtain ⟨_, _, rejectedAttains⟩ :=
    law 2 hk 1 sampleWeights hc ht ⟨0, hzero⟩ hhigh
  have hweight := (rejectedAttains 0 hell).2
  change familyWeight 1 sampleWeights (minimizingFamily sampleWeights 0) + 1 =
    mixedValue 1 sampleWeights at hweight
  rw [(actualAttains 0 hell).2] at hweight
  exact (ne_of_gt (lt_add_one _)) hweight

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨2, 1, sampleWeights⟩, {{0}}, {{1}}, ?_⟩
  change familyWeight 1 sampleWeights {{0}} ≠ familyWeight 1 sampleWeights {{1}}
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hweights : (1 : ℝ) / 2 ≠ 2 :=
    ne_of_lt (lt_trans (half_lt_self_iff.mpr zero_lt_one) one_lt_two)
  norm_num [familyWeight, weight, productOn, sampleWeights, hne]
  exact hweights

private def source : Registration arena (type_of% (@result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@result) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Domination.MixedWeightIntersecting.result.__information_unit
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
  readout := some (realize signature (fun _ p F => familyWeight p.2.1 p.2.2 F)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Domination.MixedWeightIntersecting
    definition := some {
      owner := `D5.S3.Combinatorics.Graph.Domination.MixedWeightIntersecting
      name := `D5.S3.Combinatorics.Graph.Domination.MixedWeightIntersecting.claim
      path := #[] }
    coordinates := #[0, 2, 3]
    readouts := #[{
      -- Enter the minimizing-family weight on the left of the final equality.
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{name := `autoImplicit, value := .bool false},
    {name := `relaxedAutoImplicit, value := .bool false}]

end
end Reg.D5.S3.Combinatorics.Graph.Domination.MixedWeightIntersecting
