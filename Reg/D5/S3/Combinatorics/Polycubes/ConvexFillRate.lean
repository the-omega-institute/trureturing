import D5.S3.Combinatorics.Polycubes.ConvexFillRate
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Filter Topology
open scoped BigOperators

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)
private def actual : Realization signature := realize signature (fun _ _ n => n) (fun e => nomatch e)
private def one : Realization signature := realize signature (fun _ _ _ => 1) (fun e => nomatch e)
private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(),0,1,?_⟩
  change (0 : ℕ) ≠ 1
  decide

private abbrev originArena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (left right : Fin d → ℕ) (D : ℕ),
    Complementary left right (R.readout () () D) ↔
      (0 : Axis left right → ℝ) ∈ convexHull ℝ (feasibleVectors left right D)

private theorem origin_rejected : ¬ originArena.Law one := by
  intro h
  let L : Fin 0 → ℕ := fun _ => 0
  have hpair : Complementary L L 0 := ⟨fun i => Fin.elim0 i, Nat.zero_le _, Nat.zero_le _⟩
  have h0 := (complementary_iff_origin L L 0).mp hpair
  obtain ⟨σ,hσ,_⟩ := (h L L 0).mpr h0
  have bad : feasible L L 1 σ := hσ
  unfold feasible at bad
  simp at bad

def originFamily : Registration originArena (type_of% @complementary_iff_origin) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@complementary_iff_origin,one,origin_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ origin_rejected
  dependence := depends

private abbrev rateArena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (left right : Fin d → ℕ) (D : ℕ),
    (bilateralAxes left right).card ≤ D → (feasibleVectors left right D).Nonempty →
    ∃ v ∈ convexHull ℝ (feasibleVectors left right D),
      (∀ y ∈ convexHull ℝ (feasibleVectors left right D), l1Norm v ≤ l1Norm y) ∧
      (Complementary left right (R.readout () () D) ↔ l1Norm v = 0) ∧
      ∃ N : ℕ → ℕ,
        (∀ w, 0 < w → AttainableBy left right w D (N w) ∧
          (∀ m, AttainableBy left right w D m → N w ≤ m) ∧
          (w : ℝ)*(D-(bilateralAxes left right).card/2+l1Norm v/2)-l1Norm v/2 ≤ (N w : ℝ) ∧
          (N w : ℝ) ≤ (w : ℝ)*(D-(bilateralAxes left right).card/2+l1Norm v/2)+
            ((bilateralAxes left right).card-l1Norm v)/2) ∧
        Tendsto (fun w : ℕ => (N w : ℝ)/(w : ℝ)) atTop
          (𝓝 ((D : ℝ)-(bilateralAxes left right).card/2+l1Norm v/2))

private theorem rate_rejected : ¬ rateArena.Law one := by
  intro h
  let L : Fin 0 → ℕ := fun _ => 0
  let σ : Fin 0 → Bool := fun i => Fin.elim0 i
  have hk : (bilateralAxes L L).card ≤ 0 := by decide
  have hne : (feasibleVectors L L 0).Nonempty :=
    ⟨signVector L L σ,σ,Nat.zero_le _,rfl⟩
  obtain ⟨v,_,_,hcomp,_,_,_⟩ := h L L 0 hk hne
  have hδ : l1Norm v = 0 := by
    unfold l1Norm
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
  obtain ⟨other, hbad, _⟩ := hcomp.mpr hδ
  change feasible L L 1 other at hbad
  unfold feasible at hbad
  simp at hbad

def rateFamily : Registration rateArena (type_of% @optimal_fill_rate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@optimal_fill_rate,one,rate_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rate_rejected
  dependence := depends

def originRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@complementary_iff_origin) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.ConvexFillRate.complementary_iff_origin.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ConvexFillRate.originFamily
  realizationSource := none
  generated := false
  arena := .source ⟨originArena⟩
  objectArena := .source ⟨originArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source originArena ⟨originFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ConvexFillRate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def rateRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@optimal_fill_rate) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.ConvexFillRate.optimal_fill_rate.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ConvexFillRate.rateFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rateArena⟩
  objectArena := .source ⟨rateArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rateArena ⟨rateFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ConvexFillRate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.ConvexFillRate
