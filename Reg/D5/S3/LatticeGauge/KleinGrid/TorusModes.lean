import Batteries.Tactic.OpenPrivate
import D5.S3.LatticeGauge.KleinGrid.TorusModes
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the nullity and of the angles in the gap on the torus. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.LatticeGauge.KleinGrid.TorusModes

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.LatticeGauge.KleinGrid.HoppingOperator
open _root_.D5.S3.LatticeGauge.KleinGrid.GaugeForm
open _root_.D5.S3.LatticeGauge.KleinGrid.WeightClasses
open _root_.D5.S3.LatticeGauge.KleinGrid.KleinGap
open _root_.D5.S3.LatticeGauge.KleinGrid.TorusModes
open private exists_torus_weight from D5.S3.LatticeGauge.KleinGrid.WeightClasses
open scoped Real

private theorem exists_weight (h κ : ℂ) (hh : h ∈ signs) (hκ : κ ∈ signs) :
    ∃ s : TorusFluxWeight 2 2, rowHol 2 s.hor 0 = h ∧ colHol 2 s.ver = κ ∧
      IsRealSign s.hor s.ver :=
  exists_torus_weight (n := 2) (m := 2) (S := signs) inferInstance (by decide) hh hκ

namespace TorusZeroModes

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℕ, ℕ) (fun p => TorusFluxWeight p.1 p.2) (fun _ => ℕ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ s => Module.finrank ℂ (LinearMap.ker s.D)) (fun e => nomatch e)

/-- The dimension of the kernel is replaced by one. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n m : ℕ} [NeZero n] [NeZero m] (s : TorusFluxWeight n m) (_ : Even n)
    (_ : Even m),
    R.readout () ⟨n, m⟩ s =
      (if rowHol n s.hor 0 = (-1) ^ (n / 2) ∧ colHol m s.ver = (-1) ^ (m / 2) then 4 else 0) ∧
    (rowHol n s.hor 0 = (-1) ^ (n / 2) → colHol m s.ver = (-1) ^ (m / 2) →
      ∃ b : Module.Basis (Fin 2 × Fin 2) ℂ (LinearMap.ker s.D), ∀ (a : Fin 2 × Fin 2) (u v : ℤ),
        ‖((b a : torusSpace n m 1 1) : ℤ → ℤ → ℂ) u v‖ =
          if u % 2 = ((a.1 : ℕ) : ℤ) ∧ v % 2 = ((a.2 : ℕ) : ℤ) then 1 else 0)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h := (law (refTorusWeight 2 2 (by decide)) (by decide) (by decide)).1
  simp only [rejected, realize] at h
  split_ifs at h
  exact absurd h (by decide)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨s, h1, h2, -⟩ := exists_weight (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  obtain ⟨t, h3, -⟩ := exists_weight 1 1 (Or.inl rfl) (Or.inl rfl)
  refine ⟨⟨2, 2⟩, s, t, ?_⟩
  change Module.finrank ℂ (LinearMap.ker s.D) ≠ Module.finrank ℂ (LinearMap.ker t.D)
  rw [(torus_zero_modes s (by decide) (by decide)).1,
    (torus_zero_modes t (by decide) (by decide)).1, h1, h2, h3]
  norm_num

noncomputable def source : Registration arena (type_of% @torus_zero_modes) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@torus_zero_modes, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@torus_zero_modes)
    (Realization signature) Unit Unit where
  unitName := .str ``torus_zero_modes "__information_unit"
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
    (realize signature (fun _ _ s => Module.finrank ℂ (LinearMap.ker s.D)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.TorusModes
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TorusZeroModes

namespace TorusGap

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Unit) (fun _ => ℕ) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ n => Real.sin (π / n)) (fun e => nomatch e)

/-- The factor `sin (π/n)` of the horizontal direction is replaced by two. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n m : ℕ} [NeZero n] [NeZero m] (s : TorusFluxWeight n m) (_ : Even n) (_ : Even m),
    (∀ α β : ℝ, rowHol n s.hor 0 = Complex.exp (2 * α * Complex.I) →
      colHol m s.ver = Complex.exp (2 * β * Complex.I) →
      IsLeast {r : ℝ | ∃ ν : ℂ, s.D.HasEigenvalue ν ∧ r = ‖ν‖}
        (2 * √(Real.sin (phaseDist (n / 2) α / (n / 2 : ℕ)) ^ 2 +
          Real.sin (phaseDist (m / 2) β / (m / 2 : ℕ)) ^ 2))) ∧
    (IsRealSign s.hor s.ver →
      IsLeast {r : ℝ | ∃ ν : ℂ, s.D.HasEigenvalue ν ∧ r = ‖ν‖}
        (2 * √((if rowHol n s.hor 0 = (-1) ^ (n / 2) then 0 else R.readout () () n) ^ 2 +
          (if colHol m s.ver = (-1) ^ (m / 2) then 0 else Real.sin (π / m)) ^ 2)))

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨s, h1, -, h2⟩ := exists_weight 1 1 (Or.inl rfl) (Or.inl rfl)
  have h := ((law s (by decide) (by decide)).2 h2).unique
    ((torus_gap s (by decide) (by decide)).2 h2)
  have h3 := (Real.sqrt_inj (by positivity) (by positivity)).mp
    (mul_left_cancel₀ (two_ne_zero' ℝ) h)
  rw [h1] at h3
  norm_num [rejected, realize] at h3

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (1 : ℕ), (2 : ℕ), ?_⟩
  norm_num [actual, realize]

noncomputable def source : Registration arena (type_of% @torus_gap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@torus_gap, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@torus_gap)
    (Realization signature) Unit Unit where
  unitName := .str ``torus_gap "__information_unit"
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
    (realize signature (fun _ _ n => Real.sin (π / n)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.TorusModes
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg",
        "arg", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TorusGap

end Reg.D5.S3.LatticeGauge.KleinGrid.TorusModes
