import D5.S3.LatticeGauge.KleinGrid.GaugeForm
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the hopping operators in the gauge-form theorem. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.LatticeGauge.KleinGrid.GaugeForm

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.LatticeGauge.KleinGrid.HoppingOperator
open _root_.D5.S3.LatticeGauge.KleinGrid.GaugeForm

/-- The constant function `1` on `K_{n,m}`. -/
private def constOne (n m : ℕ) : kleinSpace n m 1 1 :=
  ⟨fun _ _ => 1, fun _ _ => (one_mul 1).symm, fun _ _ => (one_mul 1).symm⟩

/-- The reference weight on `K_{2,2}` with the signs of all horizontal edges reversed. -/
private noncomputable def flipped : KleinFluxWeight 2 2 where
  hor _ _ := -1
  ver := refVer 2
  hor_t _ _ := rfl
  ver_t := (refWeight 2 2 (by decide)).ver_t
  hor_g _ _ := by simp
  ver_g := (refWeight 2 2 (by decide)).ver_g
  isPiFlux := by
    have h := (refWeight 2 2 (by decide)).isPiFlux
    refine ⟨fun _ _ => by simp, h.norm_ver, fun u v => ?_⟩
    simpa [refWeight, refHor] using h.flux u v

namespace GridGaugeForm

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℕ, ℕ) (fun p => KleinFluxWeight p.1 p.2) (fun p => Module.End ℂ (kleinSpace p.1 p.2 1 1))

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ s => s.D) (fun e => nomatch e)

/-- The operator of the weight is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n m : ℕ} (hnm : Even (n * m)),
    (∀ s : KleinFluxWeight n m, ∃ (μ : ℤ → ℤ → ℂ)
      (Φ : kleinSpace n m (rowHol n s.hor 0) (colHol m s.ver) ≃ₗ[ℂ] kleinSpace n m 1 1),
      (∀ u v, ‖μ u v‖ = 1) ∧
      (∀ f u v, (Φ f : ℤ → ℤ → ℂ) u v = μ u v * (f : ℤ → ℤ → ℂ) u v) ∧
      ∀ f, R.readout () ⟨n, m⟩ s (Φ f) = Φ ((refWeight n m hnm).op _ _ f)) ∧
    ∀ s : TorusFluxWeight n m, ∃ (μ : ℤ → ℤ → ℂ)
      (Φ : torusSpace n m (rowHol n s.hor 0) (colHol m s.ver) ≃ₗ[ℂ] torusSpace n m 1 1),
      (∀ u v, ‖μ u v‖ = 1) ∧
      (∀ f u v, (Φ f : ℤ → ℤ → ℂ) u v = μ u v * (f : ℤ → ℤ → ℂ) u v) ∧
      ∀ f, s.D (Φ f) = Φ ((refTorusWeight n m hnm).op _ _ f)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨μ, Φ, -, -, h⟩ := (law (n := 2) (m := 2) (by decide)).1 (refWeight 2 2 (by decide))
  have e1 : rowHol 2 (refWeight 2 2 (by decide)).hor 0 = 1 := by simp [rowHol, refWeight, refHor]
  have e2 : colHol 2 (refWeight 2 2 (by decide)).ver = 1 := by simp [colHol, refWeight, refVer]
  have h0 := h ⟨fun _ _ => 1, fun _ _ => by rw [e1, one_mul], fun _ _ => by rw [e2, one_mul]⟩
  have h1 := Φ.map_eq_zero_iff.mp (h0.symm.trans (LinearMap.zero_apply _))
  have h2 := congrFun (congrFun (congrArg Subtype.val h1) 0) 0
  norm_num [refWeight, KleinWeight.op, hop, refHor, refVer] at h2

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨2, 2⟩, refWeight 2 2 (by decide), flipped, fun h => ?_⟩
  have h1 := congrFun (congrFun (congrArg Subtype.val (LinearMap.congr_fun h (constOne 2 2))) 0) 0
  norm_num [actual, realize, refWeight, flipped, constOne, KleinWeight.op, hop, refHor,
    refVer] at h1

noncomputable def source : Registration arena (type_of% @grid_gauge_form) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@grid_gauge_form, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@grid_gauge_form)
    (Realization signature) Unit Unit where
  unitName := .str ``grid_gauge_form "__information_unit"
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
    owner := `D5.S3.LatticeGauge.KleinGrid.GaugeForm
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "arg", "body", "arg", "body", "arg",
        "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GridGaugeForm

end Reg.D5.S3.LatticeGauge.KleinGrid.GaugeForm
