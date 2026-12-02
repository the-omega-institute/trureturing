import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.SpectralGraph.PerronDiameter.CoordinateBounds
import Mathlib.Analysis.Real.Sqrt

namespace Reg.D5.S3.Combinatorics.SpectralGraph.PerronDiameter.CoordinateBounds

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.SpectralGraph.PerronDiameter.CoordinateBounds
open scoped BigOperators

set_option autoImplicit false

noncomputable section

universe u

abbrev Parameters := Σ ι : Type u, Fintype ι

abbrev signature : Signature where
  Params := Parameters.{u}
  State p := p.1 → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p v => letI := p.2; ∑ i, v i) (fun e => nomatch e)

def zeroFamily : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

theorem singleRoleSensitivity (law : Realization signature.{u} → Prop)
    (bad : ¬ law zeroFamily.{u}) :
    Sensitivity ⟨signature.{u}, law⟩ actual.{u} := by
  constructor
  · intro i
    refine ⟨zeroFamily, fun j hj => (hj (Subsingleton.elim j i)).elim, ?_, bad⟩
    funext e
    exact nomatch e
  · intro e
    exact nomatch e

theorem sumDependence : ObservationalDependence signature.{u} actual.{u} := by
  intro _
  refine ⟨⟨ULift.{u} Unit, inferInstance⟩, fun _ => 0, fun _ => 1, ?_⟩
  change (∑ _ : ULift.{u} Unit, (0 : ℝ)) ≠ ∑ _ : ULift.{u} Unit, (1 : ℝ)
  simp

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {ι : Type u} [Fintype ι]
    (D : ι → ι → ℝ) (d : ℝ) (v : ι → ℝ) (lam : ℝ)
    (_hcard : 2 ≤ Fintype.card ι)
    (_hdiag : ∀ i, D i i = 0) (_hsymm : ∀ i j, D i j = D j i)
    (_htriangle : ∀ i j k, D i k ≤ D i j + D j k)
    (_hentry : ∀ i j, i ≠ j → 1 ≤ D i j ∧ D i j ≤ d)
    (_hv : ∀ i, 0 ≤ v i) (_hnorm : (∑ i, v i ^ 2) = 1)
    (_heigen : ∀ i, (∑ j, D i j * v j) = lam * v i),
    (d + 1) * (Fintype.card ι : ℝ) + d - 1 ≤ 2 * d * (R.readout () ⟨ι, inferInstance⟩ v) ^ 2

abbrev TwoCoordinates := ULift.{u} (Fin 2)

def unitCoordinate : ℝ := Real.sqrt (1 / 2)

theorem unitCoordinate_nonneg : 0 ≤ unitCoordinate := Real.sqrt_nonneg _

theorem unitCoordinate_norm : (∑ _ : TwoCoordinates.{u}, unitCoordinate ^ 2) = 1 := by
  rw [unitCoordinate, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num [Fintype.card_ulift]

def unitMetric (i j : TwoCoordinates.{u}) : ℝ := if i = j then 0 else 1

theorem unitMetric_row (i : TwoCoordinates.{u}) :
    (∑ j, unitMetric i j * unitCoordinate) = 1 * unitCoordinate := by
  classical
  let j : TwoCoordinates.{u} := i
  have hcount : (Finset.univ.erase j).card = 1 := by
    simp [j, Finset.card_erase_of_mem (Finset.mem_univ i)]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have hdiag : unitMetric i j = 0 := by simp [unitMetric, j]
  rw [hdiag, zero_mul, add_zero]
  rw [Finset.sum_congr rfl (g := fun _ => unitCoordinate)]
  · simp [hcount]
  · intro k hk
    have hne : i ≠ k := ((Finset.mem_erase.mp hk).1).symm
    simp [unitMetric, hne]

private theorem zeroFamily_rejected : ¬ arena.{u}.Law zeroFamily.{u} := by
  intro h
  have bound := @h TwoCoordinates.{u} inferInstance unitMetric 1 (fun _ => unitCoordinate) 1
    (by simp) (by simp [unitMetric]) (by intro i j; simp [unitMetric, eq_comm])
    (by
      intro i j k
      by_cases hij : i = j
      · subst j
        simp [unitMetric]
      · by_cases hjk : j = k
        · subst k
          simp [unitMetric]
        · simp only [unitMetric, if_neg hij, if_neg hjk]
          split <;> norm_num)
    (by intro i j hne; simp [unitMetric, hne]) (fun _ => unitCoordinate_nonneg)
    unitCoordinate_norm unitMetric_row
  change (1 + 1 : ℝ) * (Fintype.card TwoCoordinates.{u} : ℝ) + 1 - 1 ≤
    2 * 1 * (0 : ℝ) ^ 2 at bound
  norm_num at bound

def evidence : Registration arena.{u} (type_of% @sq_sum_lower_bound.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sq_sum_lower_bound.{u}, zeroFamily, zeroFamily_rejected⟩
  sensitivity := singleRoleSensitivity arena.Law zeroFamily_rejected
  dependence := sumDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sq_sum_lower_bound.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.SpectralGraph.PerronDiameter.CoordinateBounds.unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.PerronDiameter.CoordinateBounds.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p v => letI := p.2; ∑ i, v i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.PerronDiameter.CoordinateBounds
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end

end Reg.D5.S3.Combinatorics.SpectralGraph.PerronDiameter.CoordinateBounds
