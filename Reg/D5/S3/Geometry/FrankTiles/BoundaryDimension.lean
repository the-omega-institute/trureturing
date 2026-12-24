import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.FrankTiles.BoundaryDimension

/-! Source-bound registrations for the Euclidean Hausdorff dimension of Frank tile boundaries. -/

open Filter Set MeasureTheory FrankContact
open scoped ENNReal Topology
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

namespace Reg.D5.S3.Geometry.FrankTiles.BoundaryDimension

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ≥0∞
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ k => dimH (frontier (tile k))) (fun e => nomatch e)

private theorem actualDependence : ObservationalDependence signature actual := by
  intro i
  by_contra! h
  have hz : ∀ k : ℕ, dimH (frontier (tile k)) = 0 := by
    intro k
    exact (h () k 0).trans dimH_frontier_zero
  have ht := dimH_frontier_tendsto_one
  simp only [hz] at ht
  exact zero_ne_one (tendsto_const_nhds_iff.mp ht)

private theorem sensitivity (law : Realization signature → Prop)
    (rejected : Realization signature) (bad : ¬ law rejected) :
    Sensitivity ⟨signature, law⟩ actual :=
  ⟨fun role => ⟨rejected, fun other different => (different (Subsingleton.elim other role)).elim,
    (by funext e; exact nomatch e), bad⟩, fun e => nomatch e⟩

namespace Convergence

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := Tendsto (fun k : ℕ => R.readout () () k) atTop (𝓝 (1 : ℝ≥0∞))

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  change Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 1) at h
  exact zero_ne_one (tendsto_const_nhds_iff.mp h)

def evidence : Registration arena (type_of% FrankContact.dimH_frontier_tendsto_one) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨FrankContact.dimH_frontier_tendsto_one, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law rejected rejectedLaw
  dependence := actualDependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    FrankContact.dimH_frontier_tendsto_one (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.FrankTiles.BoundaryDimension.Convergence.unit
  realizationName := `Reg.D5.S3.Geometry.FrankTiles.BoundaryDimension.Convergence.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => dimH (frontier (tile k))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FrankTiles.BoundaryDimension
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Convergence

namespace ExactFormula

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ k : ℕ, R.readout () () k =
    ENNReal.ofReal (Real.log (contactRadius k) / Real.log 3)

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  have hz := (h 0).trans (dimH_frontier_eq_contactRadius_all 0).symm
  exact one_ne_zero (hz.trans dimH_frontier_zero)


def evidence : Registration arena (type_of% FrankContact.dimH_frontier_eq_contactRadius_all) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨FrankContact.dimH_frontier_eq_contactRadius_all, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law rejected rejectedLaw
  dependence := actualDependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    FrankContact.dimH_frontier_eq_contactRadius_all (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.FrankTiles.BoundaryDimension.ExactFormula.unit
  realizationName := `Reg.D5.S3.Geometry.FrankTiles.BoundaryDimension.ExactFormula.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => dimH (frontier (tile k))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FrankTiles.BoundaryDimension
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExactFormula

namespace StrictBound

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ k : ℕ, R.readout () () k < 1

private theorem rejectedLaw : ¬ arena.Law rejected := fun h => lt_irrefl (1 : ℝ≥0∞) (h 0)


def evidence : Registration arena (type_of% FrankContact.dimH_frontier_lt_one) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨FrankContact.dimH_frontier_lt_one, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law rejected rejectedLaw
  dependence := actualDependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    FrankContact.dimH_frontier_lt_one (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.FrankTiles.BoundaryDimension.StrictBound.unit
  realizationName := `Reg.D5.S3.Geometry.FrankTiles.BoundaryDimension.StrictBound.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => dimH (frontier (tile k))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FrankTiles.BoundaryDimension
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end StrictBound

end Reg.D5.S3.Geometry.FrankTiles.BoundaryDimension
