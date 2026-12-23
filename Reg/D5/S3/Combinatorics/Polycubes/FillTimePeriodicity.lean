import D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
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

private abbrev periodArena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (left right : Fin d → ℕ) (D : ℕ),
    (bilateralAxes left right).card ≤ D → (feasibleVectors left right D).Nonempty →
      ∃ v ∈ convexHull ℝ (feasibleVectors left right D),
        (∀ u ∈ convexHull ℝ (feasibleVectors left right D), l1Norm v ≤ l1Norm u) ∧
        ∃ N : ℕ → ℕ,
          (∀ w, 0 < w → AttainableBy left right w D (N w) ∧
            ∀ n, AttainableBy left right w D n → N w ≤ n) ∧
          ∃ q : ℕ, 0 < q ∧ Even q ∧
            (∀ w, 0 < w → (N w : ℝ) + (q : ℝ)*
              ((D : ℝ)-(bilateralAxes left right).card/2+l1Norm v/2) ≤ (N (w+q) : ℝ)) ∧
            ∃ K : ℕ, ∀ w ≥ K, (N (w+q) : ℝ) = (N w : ℝ) + (q : ℝ)*
              ((R.readout () () D : ℝ)-(bilateralAxes left right).card/2+l1Norm v/2)

private theorem period_rejected : ¬ periodArena.Law one := by
  intro h
  let L : Fin 0 → ℕ := Fin.elim0
  let σ : Fin 0 → Bool := Fin.elim0
  have hk : (bilateralAxes L L).card = 0 := by decide
  have hne : (feasibleVectors L L 0).Nonempty :=
    ⟨signVector L L σ,σ,Nat.zero_le _,rfl⟩
  obtain ⟨v,_,_,N,hN,q,hq,_,_,K,hperiod⟩ := h L L 0 (by rw [hk]) hne
  have hat0 (w : ℕ) (hw : 0 < w) : AttainableBy L L w 0 0 := by
    apply (timing_criterion hw L L 0 0 (by rw [hk])).mpr
    intro t
    exact ⟨σ,Nat.zero_le _,by simp⟩
  have h0 (w : ℕ) (hw : 0 < w) : N w = 0 :=
    Nat.eq_zero_of_le_zero ((hN w hw).2 0 (hat0 w hw))
  have hv0 : l1Norm v = 0 := by
    unfold l1Norm
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
  have h := hperiod (K+1) (by omega)
  rw [h0 (K+1+q) (by omega), h0 (K+1) (by omega), hk, hv0] at h
  have hread : one.readout () () 0 = (1 : ℕ) := rfl
  rw [hread] at h
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  norm_num at h
  linarith

def periodFamily : Registration periodArena (type_of% @eventual_optimal_fill_period) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eventual_optimal_fill_period,one,period_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ period_rejected
  dependence := depends

def periodRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eventual_optimal_fill_period) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.FillTimePeriodicity.eventual_optimal_fill_period.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity.periodFamily
  realizationSource := none
  generated := false
  arena := .source ⟨periodArena⟩
  objectArena := .source ⟨periodArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source periodArena ⟨periodFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "arg", "arg", "body", "arg", "arg", "body", "arg", "arg", "arg", "arg", "body",
        "body", "body", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
