import D5.S3.Combinatorics.Polycubes.FourPatternIncidence
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! A dependent readout for the threshold above the all-negative score. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.FourPatternIncidence

open Finset
open _root_.D5.S3.Combinatorics.Polycubes.FourPatternIncidence _root_.FourPatterns
open _root_.D5.S3.Combinatorics.Polycubes.MembershipParityFill
open _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev thresholdSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℤ) (fun _ => ℤ)

private def thresholdActual : Realization thresholdSignature :=
  realize thresholdSignature (fun _ _ n => n) (fun e => nomatch e)

private def lowThreshold : Realization thresholdSignature :=
  realize thresholdSignature (fun _ _ _ => -5) (fun e => nomatch e)

private theorem thresholdDepends : ObservationalDependence thresholdSignature thresholdActual := by
  intro i
  exact ⟨(), 0, 1, by simp [thresholdActual, thresholdSignature, realize]⟩

private abbrev incidenceArena : Arena where
  signature := thresholdSignature
  Law T := ∀ {k : ℕ} (w : Fin k → ℤ) (q : ℤ)
    (M : Finset (Finset (Fin k))) (_ : ∀ i, 0 ≤ w i)
    (_ : M.card = 4) (_ : (mixed M).card ≤ 4)
    (_ : ∀ S ∈ M, ∀ U ∈ M, S ⊆ U → S = U)
    (_ : M ⊆ (thresholdSigns w q).image posSet)
    (_ : ∀ S ∈ (thresholdSigns w q).image posSet, ∃ U ∈ M, U ⊆ S),
    (mixed M).card = 4 ∧ -(∑ i,w i) < T.readout () () q ∧
    (∃ e : mixed M ≃ Fin 4, let R := M.image (fun S => (rowOf M S).map e.toEmbedding)
      R = singletonRows ∨ R = triangleAndSingleton ∨ R = triangleAndTail ∨
        R = starAndTriple ∨ R = tripleRows) ∧
    ∀ e : mixed M ≃ Fin 4,
      let n (i : Fin 4) := (axesAt M (e.symm i).val).card
      let R := M.image (fun S => (rowOf M S).map e.toEmbedding)
      (∀ i, 0 < n i) ∧ Allowed R (univ.filter (fun i => 1 < n i)) ∧
      (R = triangleAndSingleton → n 0 = 1) ∧ (R = starAndTriple → n 0 = 1)

private def starWeights : Fin 4 → ℤ := ![2,1,1,1]

private theorem low_threshold_fails : ¬ incidenceArena.Law lowThreshold := by
  intro h
  have htotal := h starWeights 1 starAndTriple (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  norm_num [lowThreshold, thresholdSignature, realize, starWeights, Fin.sum_univ_four] at htotal

def incidenceFamily : Registration incidenceArena (type_of% @classification) where
  actual := thresholdActual
  bridge := Iff.rfl
  variation := ⟨@classification, lowThreshold, low_threshold_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ low_threshold_fails
  dependence := thresholdDepends

def incidenceRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@classification) (Realization thresholdSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.FourPatternIncidence.classification.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FourPatternIncidence.incidenceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨incidenceArena⟩
  objectArena := .source ⟨incidenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source incidenceArena ⟨incidenceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize thresholdSignature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FourPatternIncidence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.FourPatternIncidence
