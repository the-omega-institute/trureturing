import D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod
open _root_.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

private def one : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(),0,1,?_⟩
  change (0 : ℕ) ≠ 1
  decide

private abbrev effectivePeriodArena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (left right : Fin d → ℕ) (D : ℕ),
    (bilateralAxes left right).card ≤ D → (feasibleVectors left right D).Nonempty →
      let k := (bilateralAxes left right).card
      let M := denominatorBound (k + 1)
      let q := 2 * M
      let K := 3 * k * M + 1
      0 < q ∧ Even q ∧
      ∃ v ∈ convexHull ℝ (feasibleVectors left right D),
        (∀ u ∈ convexHull ℝ (feasibleVectors left right D), l1Norm v ≤ l1Norm u) ∧
        ∃ N : ℕ → ℕ,
          (∀ w, 0 < w → AttainableBy left right w (R.readout () () D) (N w) ∧
            ∀ n, AttainableBy left right w D n → N w ≤ n) ∧
          (∀ w, 0 < w → (N w : ℝ) + (q : ℝ) *
            ((D : ℝ) - k / 2 + l1Norm v / 2) ≤ (N (w + q) : ℝ)) ∧
          ∀ w ≥ K, (N (w + q) : ℝ) = (N w : ℝ) + (q : ℝ) *
            ((D : ℝ) - k / 2 + l1Norm v / 2)

private theorem effective_period_rejected : ¬ effectivePeriodArena.Law one := by
  intro h
  let L : Fin 0 → ℕ := Fin.elim0
  let σ : Fin 0 → Bool := Fin.elim0
  have hk : (bilateralAxes L L).card = 0 := by decide
  have hne : (feasibleVectors L L 0).Nonempty :=
    ⟨signVector L L σ,σ,Nat.zero_le _,rfl⟩
  obtain ⟨_,_,_,_,_,N,hN,_⟩ := h L L 0 (by rw [hk]) hne
  have hbad : AttainableBy L L 1 1 (N 1) := (hN 1 Nat.one_pos).1
  obtain ⟨_,_,⟨_,s,_,hs⟩,_⟩ := hbad
  simp [coarseDist, Finset.univ_eq_empty] at hs

def effectivePeriodFamily : Registration effectivePeriodArena (type_of% @effective_optimal_fill_period) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@effective_optimal_fill_period,one,effective_period_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ effective_period_rejected
  dependence := depends

def effectivePeriodRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@effective_optimal_fill_period) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod.effective_optimal_fill_period.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod.effectivePeriodFamily
  realizationSource := none
  generated := false
  arena := .source ⟨effectivePeriodArena⟩
  objectArena := .source ⟨effectivePeriodArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source effectivePeriodArena ⟨effectivePeriodFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "body", "arg", "arg", "arg", "body", "fn", "arg", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev certifiedProbeArena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (left right : Fin d → ℕ) (D p : ℕ),
    (bilateralAxes left right).card ≤ D → (feasibleVectors left right D).Nonempty →
    0 < p → Even p → ∀ x : Option (Axis left right) → ℝ,
    x ∈ halfspaces (scoreMatrix (signFamily left right D))
      (scoreRhs (signFamily left right D) (bilateralAxes left right).card) →
    (∀ y ∈ halfspaces (scoreMatrix (signFamily left right D))
      (scoreRhs (signFamily left right D) (bilateralAxes left right).card), y none ≤ x none) →
    (∀ i : Axis left right, ∃ z : ℤ, (p : ℝ) * x (some i) = 2 * (z : ℝ)) →
    let k := (bilateralAxes left right).card
    let M := denominatorBound (k + 1)
    let K := 3 * k * M + 1
    ∃ v ∈ convexHull ℝ (feasibleVectors left right D),
      (∀ u ∈ convexHull ℝ (feasibleVectors left right D), l1Norm v ≤ l1Norm u) ∧
      ∃ N : ℕ → ℕ,
        (∀ w, 0 < w → AttainableBy left right w (R.readout () () D) (N w) ∧
          ∀ n, AttainableBy left right w D n → N w ≤ n) ∧
        (∀ w, 0 < w → (N w : ℝ) + (p : ℝ) *
          ((D : ℝ) - k / 2 + l1Norm v / 2) ≤ (N (w + p) : ℝ)) ∧
        ∀ w ≥ K, (N (w + p) : ℝ) = (N w : ℝ) + (p : ℝ) *
          ((D : ℝ) - k / 2 + l1Norm v / 2)

private theorem certified_probe_rejected : ¬ certifiedProbeArena.Law one := by
  classical
  intro h
  let L : Fin 0 → ℕ := Fin.elim0
  let σ : Fin 0 → Bool := Fin.elim0
  have hk : (bilateralAxes L L).card = 0 := by decide
  have hne : (feasibleVectors L L 0).Nonempty :=
    ⟨signVector L L σ, σ, Nat.zero_le _, rfl⟩
  obtain ⟨_, _, hzero⟩ := score_polytope (signFamily L L 0) (bilateralAxes L L).card
  have hmax (y : Option (Axis L L) → ℝ) (hy : y ∈
      halfspaces (scoreMatrix (signFamily L L 0)) (scoreRhs (signFamily L L 0) (bilateralAxes L L).card)) :
      y none ≤ (0 : Option (Axis L L) → ℝ) none := by
    have hbound := ((score_constraints _ _ y).mp hy).1 none
    simp [scoreBound, hk] at hbound ⊢
    linarith
  obtain ⟨_, _, _, N, hN, _⟩ := h L L 0 2 (by rw [hk]) hne (by decide) ⟨1, by decide⟩
    0 hzero hmax (fun _ => ⟨0, by norm_num⟩)
  have hbad : AttainableBy L L 1 1 (N 1) := (hN 1 Nat.one_pos).1
  obtain ⟨_, _, ⟨_, s, _, hs⟩, _⟩ := hbad
  simp [coarseDist, Finset.univ_eq_empty] at hs

def certifiedProbeFamily : Registration certifiedProbeArena (type_of% @optimal_fill_period_of_even_optimal_probe) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@optimal_fill_period_of_even_optimal_probe,one,certified_probe_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ certified_probe_rejected
  dependence := depends

def certifiedProbeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@optimal_fill_period_of_even_optimal_probe) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod.optimal_fill_period_of_even_optimal_probe.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod.certifiedProbeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨certifiedProbeArena⟩
  objectArena := .source ⟨certifiedProbeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source certifiedProbeArena ⟨certifiedProbeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "arg", "body", "fn", "arg", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod
