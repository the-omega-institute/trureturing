import Batteries.Tactic.OpenPrivate
import D5.S3.LatticeGauge.KleinGrid.WeightPerturbation
import D5.S3.LatticeGauge.KleinGrid.KleinZeroModes
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the operator and of the dimerisation parameter. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.LatticeGauge.KleinGrid.WeightPerturbation

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.LatticeGauge.KleinGrid.HoppingOperator
open _root_.D5.S3.LatticeGauge.KleinGrid.GaugeForm
open _root_.D5.S3.LatticeGauge.KleinGrid.WeightClasses
open _root_.D5.S3.LatticeGauge.KleinGrid.KleinZeroModes
open _root_.D5.S3.LatticeGauge.KleinGrid.WeightPerturbation
open private exists_klein_weight from D5.S3.LatticeGauge.KleinGrid.WeightClasses

/-- The weight with the constant real value `c` on all edges of `K_{n,m}`. -/
private def constWeight (n m : ℕ) (c : ℝ) : KleinWeight n m where
  hor _ _ := c
  ver _ _ := c
  hor_t _ _ := rfl
  ver_t _ _ := rfl
  hor_g _ _ := (Complex.conj_ofReal c).symm
  ver_g _ _ := rfl

/-- The constant function `1` on `K_{n,m}`. -/
private def constOne (n m : ℕ) : kleinSpace n m 1 1 :=
  ⟨fun _ _ => 1, fun _ _ => (one_mul 1).symm, fun _ _ => (one_mul 1).symm⟩

namespace KleinGenericInvertible

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℕ, ℕ) (fun p => KleinWeight p.1 p.2) (fun p => Module.End ℂ (kleinSpace p.1 p.2 1 1))

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ s => s.D) (fun e => nomatch e)

/-- The operator of the weight is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n m : ℕ} [NeZero n] [NeZero m],
    (Function.Bijective fun s : {s : KleinWeight n m // IsRealWeight s} => edgeCoord s.1) ∧
    ∃ p : MvPolynomial ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℝ, p ≠ 0 ∧
      ∀ s : KleinWeight n m,
        IsRealWeight s → (MvPolynomial.eval (edgeCoord s) p ≠ 0 ↔ IsUnit (R.readout () ⟨n, m⟩ s))

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨h1, p, h2, h3⟩ := law (n := 2) (m := 2)
  apply h2
  refine MvPolynomial.funext fun x => ?_
  obtain ⟨⟨s, hs⟩, rfl⟩ := h1.2 x
  rw [map_zero]
  by_contra h4
  have h5 : IsUnit (0 : Module.End ℂ (kleinSpace 2 2 1 1)) := (h3 s hs).mp h4
  have h6 := LinearMap.congr_fun (isUnit_zero_iff.mp h5) (constOne 2 2)
  have h7 := congrFun (congrFun (congrArg Subtype.val h6) 0) 0
  norm_num [constOne] at h7

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨2, 2⟩, constWeight 2 2 1, constWeight 2 2 0, fun h => ?_⟩
  have h1 := congrFun (congrFun (congrArg Subtype.val (LinearMap.congr_fun h (constOne 2 2))) 0) 0
  norm_num [actual, realize, constWeight, constOne, KleinWeight.op, hop] at h1

noncomputable def source : Registration arena (type_of% @klein_generic_invertible) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@klein_generic_invertible, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@klein_generic_invertible)
    (Realization signature) Unit Unit where
  unitName := .str ``klein_generic_invertible "__information_unit"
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
  readout := some
    (realize signature (fun _ _ s => s.D) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.WeightPerturbation
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "body", "arg", "body", "body",
        "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end KleinGenericInvertible

namespace KleinDimerisedGap

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Unit) (fun _ => ℝ) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ d => min |d| 1) (fun e => nomatch e)

/-- The gap is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n m : ℕ} [NeZero n] [NeZero m] (s : KleinFluxWeight n m) (hm : Even m)
    (_ : LinearMap.ker s.D ≠ ⊥) (d : ℝ),
    IsLeast {r : ℝ | ∃ ν : ℂ,
      (dimerise s.toKleinWeight hm d).D.HasEigenvalue ν ∧ r = ‖ν‖} (2 * R.readout () () d)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨s, h1, h2, -⟩ := exists_klein_weight (n := 2) (m := 2) (S := signs) inferInstance
    (h := -1) (κ := 1) (Or.inr rfl) (by norm_num) (Or.inl rfl)
  have hs : LinearMap.ker s.D ≠ ⊥ := by
    intro h
    have h3 := (klein_nullity s (by decide)).1
    rw [h, h1, h2, finrank_bot] at h3
    norm_num at h3
  have h := (law s (by decide) hs 1).unique (klein_dimerised_gap s (by decide) hs 1)
  norm_num [rejected, realize] at h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
  norm_num [actual, realize]

noncomputable def source : Registration arena (type_of% @klein_dimerised_gap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@klein_dimerised_gap, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@klein_dimerised_gap)
    (Realization signature) Unit Unit where
  unitName := .str ``klein_dimerised_gap "__information_unit"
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
  readout := some
    (realize signature (fun _ _ d => min |d| 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.WeightPerturbation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end KleinDimerisedGap

end Reg.D5.S3.LatticeGauge.KleinGrid.WeightPerturbation
