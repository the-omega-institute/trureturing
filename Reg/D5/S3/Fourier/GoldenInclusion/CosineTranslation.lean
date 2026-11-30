import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Fourier.GoldenInclusion.CosineTranslation
import Reg.Support.SingleDependentReadout

/-! Source-bound observations for the golden cosine translation laws. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set LeanInformationAudit
open _root_.D5.S3.Fourier.GoldenInclusion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support

namespace Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation

local notation "φ" => Real.goldenRatio

private abbrev signature (X Y : Type) :=
  SingleDependentReadout.signature Unit (fun _ => X) (fun _ => Y)

private theorem observe {X Y : Type} {f : X → Y}
    (h : ∃ x y, f x ≠ f y) :
    ObservationalDependence (signature X Y)
      (realize (signature X Y) (fun _ _ x => f x) (fun e => nomatch e)) := by
  obtain ⟨x, y, hxy⟩ := h
  exact fun _ => ⟨(), x, y, hxy⟩

private theorem int_cast_ne_half (n : ℤ) : (n : ℝ) ≠ 1 / 2 := by
  intro h
  have hreal : (2 : ℝ) * (n : ℝ) = 1 := by linarith
  have hint : 2 * n = 1 := by exact_mod_cast hreal
  omega

private abbrev phaseHalf : Torus := timePhase (1 / 2)

private theorem phaseHalf_ne_zero : phaseHalf ≠ 0 := by
  intro h
  have hf : ((↑(1 / 2 : ℝ)) : UnitAddCircle) = 0 := congrArg Prod.fst h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hf
  exact int_cast_ne_half n (by simpa [zsmul_eq_mul] using hn)

private theorem torusCosine_zero : torusCosine 0 = 6 :=
  (torusCosine_eq_six_iff 0).2 rfl

private theorem torusDisplacement_zero : torusDisplacement 0 = 0 :=
  (torusDisplacement_eq_zero_iff 0).2 rfl

private theorem timePhase_dependence : ∃ x y, timePhase x ≠ timePhase y :=
  ⟨1 / 2, 0, by simpa only [timePhase_zero] using phaseHalf_ne_zero⟩

private theorem torusCosine_dependence : ∃ x y, torusCosine x ≠ torusCosine y :=
  ⟨phaseHalf, 0, fun h => phaseHalf_ne_zero
    ((torusCosine_eq_six_iff phaseHalf).1 (h.trans torusCosine_zero))⟩

private theorem torusDisplacement_dependence :
    ∃ x y, torusDisplacement x ≠ torusDisplacement y :=
  ⟨phaseHalf, 0, fun h => phaseHalf_ne_zero
    ((torusDisplacement_eq_zero_iff phaseHalf).1 (h.trans torusDisplacement_zero))⟩

private theorem cosineSum_dependence : ∃ x y, cosineSum x ≠ cosineSum y := by
  exact ⟨1 / 2, 0, by
    rw [cosineSum_eq_torusCosine, cosineSum_eq_torusCosine, timePhase_zero]
    exact fun h => phaseHalf_ne_zero
      ((torusCosine_eq_six_iff phaseHalf).1 (h.trans torusCosine_zero))⟩

private theorem translationError_dependence : ∃ x y, translationError x ≠ translationError y :=
  ⟨1, 0, fun h => one_ne_zero
    ((translationError_eq_zero_iff 1).1 (h.trans ((translationError_eq_zero_iff 0).2 rfl)))⟩

private theorem almostPeriods_neg_one : almostPeriods (-1) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro τ hτ
  have h := (mem_almostPeriods_iff (-1) τ).mp hτ
  linarith [torusDisplacement_nonneg (timePhase τ)]

private theorem almostPeriods_dependence : ∃ x y, almostPeriods x ≠ almostPeriods y := by
  refine ⟨-1, 0, fun h => ?_⟩
  have hm : (0 : ℝ) ∈ almostPeriods 0 :=
    (mem_almostPeriods_iff 0 0).mpr (by simp [torusDisplacement_zero])
  rw [← h, almostPeriods_neg_one] at hm
  exact hm

private theorem inclusionLengths_dependence :
    ∃ x y, inclusionLengths x ≠ inclusionLengths y := by
  refine ⟨1, -1, fun h => ?_⟩
  obtain ⟨L, hL⟩ := inclusionLengths_nonempty zero_lt_one
  rw [h] at hL
  change 0 < L ∧ ∀ a : ℝ, ∃ τ ∈ almostPeriods (-1), τ ∈ Icc a (a + L) at hL
  obtain ⟨τ, hτ, _⟩ := hL.2 0
  rw [almostPeriods_neg_one] at hτ
  exact hτ

private theorem not_continuous_spike {X Y : Type} [TopologicalSpace X]
    [PreconnectedSpace X] [DecidableEq X] [TopologicalSpace Y] [T1Space Y]
    (x₀ x₁ : X) (h₁ : x₁ ≠ x₀) {y₀ y₁ : Y} (hy : y₀ ≠ y₁) :
    ¬ Continuous (fun x => if x = x₀ then y₀ else y₁) := by
  intro h
  have hp : (fun x => if x = x₀ then y₀ else y₁) ⁻¹' {y₀} = {x₀} := by
    ext x
    by_cases hx : x = x₀
    · simp [hx]
    · simp [hx, hy.symm]
  have hq : (fun x => if x = x₀ then y₀ else y₁) ⁻¹' {y₁} = {x₀}ᶜ := by
    ext x
    by_cases hx : x = x₀
    · simp [hx, hy]
    · simp [hx]
  have hc : IsClosed ({x₀} : Set X) := hp ▸ isClosed_singleton.preimage h
  have hqc : IsClosed ({x₀}ᶜ : Set X) := hq ▸ isClosed_singleton.preimage h
  have ho : IsOpen ({x₀} : Set X) := by simpa only [compl_compl] using hqc.isOpen_compl
  rcases isClopen_iff.mp ⟨hc, ho⟩ with he | hu
  · have hx : x₀ ∈ ({x₀} : Set X) := Set.mem_singleton _
    rw [he] at hx
    exact hx
  · exact h₁ (Set.mem_singleton_iff.mp (hu.symm ▸ Set.mem_univ x₁))

namespace TimePhaseZero

def arena : Arena where
  signature := (signature (ℝ) (Torus))
  Law r := r.readout () () 0 = 0

private def bad : Realization arena.signature :=
  realize (signature (ℝ) (Torus)) (fun _ _ _ => phaseHalf) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  exact phaseHalf_ne_zero h

def family : Registration arena (type_of% @timePhase_zero) where
  actual := realize (signature (ℝ) (Torus))
    (fun _ _ x => timePhase x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@timePhase_zero, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe timePhase_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@timePhase_zero) (Realization (signature (ℝ) (Torus))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.timePhase_zero.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation.TimePhaseZero.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (ℝ) (Torus))
    (fun _ _ x => timePhase x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineTranslation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TimePhaseZero

namespace TimePhaseAdd

def arena : Arena where
  signature := (signature (ℝ) (Torus))
  Law r := ∀ t s : ℝ, r.readout () () (t + s) = timePhase t + timePhase s

private def bad : Realization arena.signature :=
  realize (signature (ℝ) (Torus)) (fun _ _ _ => phaseHalf) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  exact phaseHalf_ne_zero (by simpa [bad, realize] using h 0 0)

def family : Registration arena (type_of% @timePhase_add) where
  actual := realize (signature (ℝ) (Torus))
    (fun _ _ x => timePhase x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@timePhase_add, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe timePhase_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@timePhase_add) (Realization (signature (ℝ) (Torus))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.timePhase_add.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation.TimePhaseAdd.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (ℝ) (Torus))
    (fun _ _ x => timePhase x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineTranslation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TimePhaseAdd

namespace ContinuousTimePhase

def arena : Arena where
  signature := (signature (ℝ) (Torus))
  Law r := Continuous (r.readout () ())

private def bad : Realization arena.signature :=
  realize (signature (ℝ) (Torus)) (fun _ _ x => if x = 0 then phaseHalf else 0) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  exact not_continuous_spike (0 : ℝ) 1 (by norm_num) phaseHalf_ne_zero h

def family : Registration arena (type_of% @continuous_timePhase) where
  actual := realize (signature (ℝ) (Torus))
    (fun _ _ x => timePhase x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@continuous_timePhase, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe timePhase_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@continuous_timePhase) (Realization (signature (ℝ) (Torus))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.continuous_timePhase.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation.ContinuousTimePhase.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (ℝ) (Torus))
    (fun _ _ x => timePhase x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineTranslation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ContinuousTimePhase

namespace ContinuousTorusCosine

def arena : Arena where
  signature := (signature (Torus) (ℝ))
  Law r := Continuous (r.readout () ())

private def bad : Realization arena.signature :=
  realize (signature (Torus) (ℝ)) (fun _ _ x => if x = 0 then (1 : ℝ) else 0) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  exact not_continuous_spike (0 : Torus) phaseHalf phaseHalf_ne_zero (by norm_num : (1 : ℝ) ≠ 0) h

def family : Registration arena (type_of% @continuous_torusCosine) where
  actual := realize (signature (Torus) (ℝ))
    (fun _ _ x => torusCosine x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@continuous_torusCosine, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe torusCosine_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@continuous_torusCosine) (Realization (signature (Torus) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.continuous_torusCosine.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation.ContinuousTorusCosine.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (Torus) (ℝ))
    (fun _ _ x => torusCosine x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineTranslation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ContinuousTorusCosine

namespace TorusCosineCoeEqProduct

def arena : Arena where
  signature := (signature (Torus) (ℝ))
  Law r := ∀ x y : ℝ, r.readout () () (↑x, ↑y) =
      8 * Real.cos (Real.pi * y) ^ 2 * Real.cos (Real.pi * (x + y)) ^ 2 - 2

private def bad : Realization arena.signature :=
  realize (signature (Torus) (ℝ)) (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  have hzero := h 0 0
  norm_num [bad, realize] at hzero

def family : Registration arena (type_of% @torusCosine_coe_eq_product) where
  actual := realize (signature (Torus) (ℝ))
    (fun _ _ x => torusCosine x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@torusCosine_coe_eq_product, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe torusCosine_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@torusCosine_coe_eq_product) (Realization (signature (Torus) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.torusCosine_coe_eq_product.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation.TorusCosineCoeEqProduct.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (Torus) (ℝ))
    (fun _ _ x => torusCosine x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineTranslation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TorusCosineCoeEqProduct

namespace TorusCosineCoeEqSum

def arena : Arena where
  signature := (signature (Torus) (ℝ))
  Law r := ∀ x y : ℝ, r.readout () () (↑x, ↑y) =
      Real.cos (2 * Real.pi * x) + 2 * Real.cos (2 * Real.pi * y) +
        2 * Real.cos (2 * Real.pi * (x + y)) + Real.cos (2 * Real.pi * (x + 2 * y))

private def bad : Realization arena.signature :=
  realize (signature (Torus) (ℝ)) (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  have hzero := h 0 0
  norm_num [bad, realize] at hzero

def family : Registration arena (type_of% @torusCosine_coe_eq_sum) where
  actual := realize (signature (Torus) (ℝ))
    (fun _ _ x => torusCosine x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@torusCosine_coe_eq_sum, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe torusCosine_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@torusCosine_coe_eq_sum) (Realization (signature (Torus) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.torusCosine_coe_eq_sum.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation.TorusCosineCoeEqSum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (Torus) (ℝ))
    (fun _ _ x => torusCosine x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineTranslation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TorusCosineCoeEqSum

namespace CosineSumEqTorusCosine

def arena : Arena where
  signature := (signature (ℝ) (ℝ))
  Law r := ∀ t : ℝ, r.readout () () t = torusCosine (timePhase t)

private def bad : Realization arena.signature :=
  realize (signature (ℝ) (ℝ)) (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  exact (by norm_num : (0 : ℝ) ≠ 6) ((h 0).trans (by simpa using torusCosine_zero))

def family : Registration arena (type_of% @cosineSum_eq_torusCosine) where
  actual := realize (signature (ℝ) (ℝ))
    (fun _ _ x => cosineSum x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@cosineSum_eq_torusCosine, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe cosineSum_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cosineSum_eq_torusCosine) (Realization (signature (ℝ) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.cosineSum_eq_torusCosine.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation.CosineSumEqTorusCosine.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (ℝ) (ℝ))
    (fun _ _ x => cosineSum x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineTranslation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CosineSumEqTorusCosine

namespace CosineSumEqProduct

def arena : Arena where
  signature := (signature (ℝ) (ℝ))
  Law r := ∀ t : ℝ, r.readout () () t = 8 * Real.cos (Real.pi * φ * t) ^ 2 *
      Real.cos (Real.pi * φ ^ 2 * t) ^ 2 - 2

private def bad : Realization arena.signature :=
  realize (signature (ℝ) (ℝ)) (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  have hzero := h 0
  norm_num [bad, realize] at hzero

def family : Registration arena (type_of% @cosineSum_eq_product) where
  actual := realize (signature (ℝ) (ℝ))
    (fun _ _ x => cosineSum x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@cosineSum_eq_product, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe cosineSum_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cosineSum_eq_product) (Realization (signature (ℝ) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.cosineSum_eq_product.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation.CosineSumEqProduct.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (ℝ) (ℝ))
    (fun _ _ x => cosineSum x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineTranslation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CosineSumEqProduct

namespace TorusCosineEqSixIff

def arena : Arena where
  signature := (signature (Torus) (ℝ))
  Law r := ∀ z : Torus, r.readout () () z = 6 ↔ z = 0

private def bad : Realization arena.signature :=
  realize (signature (Torus) (ℝ)) (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  exact (by norm_num : (0 : ℝ) ≠ 6) ((h 0).mpr rfl)

def family : Registration arena (type_of% @torusCosine_eq_six_iff) where
  actual := realize (signature (Torus) (ℝ))
    (fun _ _ x => torusCosine x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@torusCosine_eq_six_iff, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe torusCosine_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@torusCosine_eq_six_iff) (Realization (signature (Torus) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.torusCosine_eq_six_iff.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation.TorusCosineEqSixIff.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (Torus) (ℝ))
    (fun _ _ x => torusCosine x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineTranslation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TorusCosineEqSixIff

namespace LeTorusDisplacement

def arena : Arena where
  signature := (signature (Torus) (ℝ))
  Law r := ∀ h z : Torus, |torusCosine (z + h) - torusCosine z| ≤ r.readout () () h

private def bad : Realization arena.signature :=
  realize (signature (Torus) (ℝ)) (fun _ _ _ => -1) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  have hzero := h 0 0
  norm_num [bad, realize] at hzero

def family : Registration arena (type_of% @le_torusDisplacement) where
  actual := realize (signature (Torus) (ℝ))
    (fun _ _ x => torusDisplacement x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@le_torusDisplacement, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe torusDisplacement_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@le_torusDisplacement) (Realization (signature (Torus) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.le_torusDisplacement.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation.LeTorusDisplacement.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (Torus) (ℝ))
    (fun _ _ x => torusDisplacement x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineTranslation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LeTorusDisplacement

namespace TorusDisplacementNonneg

def arena : Arena where
  signature := (signature (Torus) (ℝ))
  Law r := ∀ h : Torus, 0 ≤ r.readout () () h

private def bad : Realization arena.signature :=
  realize (signature (Torus) (ℝ)) (fun _ _ _ => -1) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  exact (by norm_num : ¬ (0 : ℝ) ≤ -1) (h 0)

def family : Registration arena (type_of% @torusDisplacement_nonneg) where
  actual := realize (signature (Torus) (ℝ))
    (fun _ _ x => torusDisplacement x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@torusDisplacement_nonneg, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe torusDisplacement_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@torusDisplacement_nonneg) (Realization (signature (Torus) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.torusDisplacement_nonneg.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation.TorusDisplacementNonneg.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (Torus) (ℝ))
    (fun _ _ x => torusDisplacement x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineTranslation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TorusDisplacementNonneg

namespace TranslationErrorEqTorusDisplacement

def arena : Arena where
  signature := (signature (ℝ) (ℝ))
  Law r := ∀ τ : ℝ, r.readout () () τ = torusDisplacement (timePhase τ)

private def bad : Realization arena.signature :=
  realize (signature (ℝ) (ℝ)) (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  exact one_ne_zero ((h 0).trans (by simpa using torusDisplacement_zero))

def family : Registration arena (type_of% @translationError_eq_torusDisplacement) where
  actual := realize (signature (ℝ) (ℝ))
    (fun _ _ x => translationError x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@translationError_eq_torusDisplacement, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe translationError_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@translationError_eq_torusDisplacement) (Realization (signature (ℝ) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.translationError_eq_torusDisplacement.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation.TranslationErrorEqTorusDisplacement.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (ℝ) (ℝ))
    (fun _ _ x => translationError x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineTranslation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TranslationErrorEqTorusDisplacement

namespace ContinuousTorusDisplacement

def arena : Arena where
  signature := (signature (Torus) (ℝ))
  Law r := Continuous (r.readout () ())

private def bad : Realization arena.signature :=
  realize (signature (Torus) (ℝ)) (fun _ _ x => if x = 0 then (1 : ℝ) else 0) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  exact not_continuous_spike (0 : Torus) phaseHalf phaseHalf_ne_zero (by norm_num : (1 : ℝ) ≠ 0) h

def family : Registration arena (type_of% @continuous_torusDisplacement) where
  actual := realize (signature (Torus) (ℝ))
    (fun _ _ x => torusDisplacement x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@continuous_torusDisplacement, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe torusDisplacement_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@continuous_torusDisplacement) (Realization (signature (Torus) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.continuous_torusDisplacement.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation.ContinuousTorusDisplacement.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (Torus) (ℝ))
    (fun _ _ x => torusDisplacement x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineTranslation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ContinuousTorusDisplacement

namespace TorusDisplacementEqZeroIff

def arena : Arena where
  signature := (signature (Torus) (ℝ))
  Law r := ∀ h : Torus, r.readout () () h = 0 ↔ h = 0

private def bad : Realization arena.signature :=
  realize (signature (Torus) (ℝ)) (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  exact one_ne_zero ((h 0).mpr rfl)

def family : Registration arena (type_of% @torusDisplacement_eq_zero_iff) where
  actual := realize (signature (Torus) (ℝ))
    (fun _ _ x => torusDisplacement x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@torusDisplacement_eq_zero_iff, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe torusDisplacement_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@torusDisplacement_eq_zero_iff) (Realization (signature (Torus) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.torusDisplacement_eq_zero_iff.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation.TorusDisplacementEqZeroIff.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (Torus) (ℝ))
    (fun _ _ x => torusDisplacement x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineTranslation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TorusDisplacementEqZeroIff

namespace TorusDisplacementCoeEqZeroIff

def arena : Arena where
  signature := (signature (Torus) (ℝ))
  Law r := ∀ x y : ℝ, r.readout () () (↑x, ↑y) = 0 ↔
      ∃ n m : ℤ, (n : ℝ) = x ∧ (m : ℝ) = y

private def bad : Realization arena.signature :=
  realize (signature (Torus) (ℝ)) (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  exact one_ne_zero ((h 0 0).mpr ⟨0, 0, Int.cast_zero, Int.cast_zero⟩)

def family : Registration arena (type_of% @torusDisplacement_coe_eq_zero_iff) where
  actual := realize (signature (Torus) (ℝ))
    (fun _ _ x => torusDisplacement x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@torusDisplacement_coe_eq_zero_iff, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe torusDisplacement_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@torusDisplacement_coe_eq_zero_iff) (Realization (signature (Torus) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.torusDisplacement_coe_eq_zero_iff.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation.TorusDisplacementCoeEqZeroIff.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (Torus) (ℝ))
    (fun _ _ x => torusDisplacement x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineTranslation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TorusDisplacementCoeEqZeroIff

namespace TranslationErrorEqZeroIff

def arena : Arena where
  signature := (signature (ℝ) (ℝ))
  Law r := ∀ τ : ℝ, r.readout () () τ = 0 ↔ τ = 0

private def bad : Realization arena.signature :=
  realize (signature (ℝ) (ℝ)) (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  exact one_ne_zero ((h 0).mpr rfl)

def family : Registration arena (type_of% @translationError_eq_zero_iff) where
  actual := realize (signature (ℝ) (ℝ))
    (fun _ _ x => translationError x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@translationError_eq_zero_iff, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe translationError_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@translationError_eq_zero_iff) (Realization (signature (ℝ) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.translationError_eq_zero_iff.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation.TranslationErrorEqZeroIff.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (ℝ) (ℝ))
    (fun _ _ x => translationError x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineTranslation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TranslationErrorEqZeroIff

namespace TorusDisplacementLocalizes

def arena : Arena where
  signature := (signature (Torus) (ℝ))
  Law r := ∀ {δ : ℝ}, 0 < δ →
      ∃ η > 0, ∀ h : Torus, r.readout () () h ≤ η → dist h 0 < δ

private def bad : Realization arena.signature :=
  realize (signature (Torus) (ℝ)) (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  obtain ⟨η, hη, hnear⟩ := h (dist_pos.mpr phaseHalf_ne_zero)
  exact (lt_irrefl _) (hnear phaseHalf hη.le)

def family : Registration arena (type_of% @torusDisplacement_localizes) where
  actual := realize (signature (Torus) (ℝ))
    (fun _ _ x => torusDisplacement x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@torusDisplacement_localizes, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe torusDisplacement_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@torusDisplacement_localizes) (Realization (signature (Torus) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.torusDisplacement_localizes.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation.TorusDisplacementLocalizes.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (Torus) (ℝ))
    (fun _ _ x => torusDisplacement x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineTranslation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TorusDisplacementLocalizes

namespace MemAlmostPeriodsIff

def arena : Arena where
  signature := (signature (ℝ) (Set ℝ))
  Law r := ∀ ε τ : ℝ, τ ∈ r.readout () () ε ↔ torusDisplacement (timePhase τ) ≤ ε

private def bad : Realization arena.signature :=
  realize (signature (ℝ) (Set ℝ)) (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  exact (h 0 0).mpr (by simpa [torusDisplacement_zero])

def family : Registration arena (type_of% @mem_almostPeriods_iff) where
  actual := realize (signature (ℝ) (Set ℝ))
    (fun _ _ x => almostPeriods x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@mem_almostPeriods_iff, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe almostPeriods_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_almostPeriods_iff) (Realization (signature (ℝ) (Set ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.mem_almostPeriods_iff.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation.MemAlmostPeriodsIff.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (ℝ) (Set ℝ))
    (fun _ _ x => almostPeriods x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineTranslation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MemAlmostPeriodsIff

namespace IsClosedAlmostPeriods

def arena : Arena where
  signature := (signature (ℝ) (Set ℝ))
  Law r := ∀ ε : ℝ, IsClosed (r.readout () () ε)

private def bad : Realization arena.signature :=
  realize (signature (ℝ) (Set ℝ)) (fun _ _ _ => ({0} : Set ℝ)ᶜ) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  have hc : IsClosed ({0}ᶜ : Set ℝ) := h 0
  rcases isClopen_iff.mp ⟨hc, isClosed_singleton.isOpen_compl⟩ with hempty | huniv
  · have hmem : (1 : ℝ) ∈ ({0}ᶜ : Set ℝ) := by norm_num
    rw [hempty] at hmem
    exact hmem
  · have hmem : (0 : ℝ) ∈ ({0}ᶜ : Set ℝ) := huniv.symm ▸ Set.mem_univ 0
    simp at hmem

def family : Registration arena (type_of% @isClosed_almostPeriods) where
  actual := realize (signature (ℝ) (Set ℝ))
    (fun _ _ x => almostPeriods x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@isClosed_almostPeriods, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe almostPeriods_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isClosed_almostPeriods) (Realization (signature (ℝ) (Set ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.isClosed_almostPeriods.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation.IsClosedAlmostPeriods.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (ℝ) (Set ℝ))
    (fun _ _ x => almostPeriods x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineTranslation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IsClosedAlmostPeriods

namespace AlmostPeriodsLocalize

def arena : Arena where
  signature := (signature (ℝ) (Set ℝ))
  Law r := ∀ {δ : ℝ}, 0 < δ →
      ∃ η > 0, ∀ τ ∈ r.readout () () η,
        |τ - round τ| < δ ∧ |φ * τ - round (φ * τ)| < δ

private def bad : Realization arena.signature :=
  realize (signature (ℝ) (Set ℝ)) (fun _ _ _ => Set.univ) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  have hpos : 0 < |(1 / 2 : ℝ) - ↑(round (1 / 2 : ℝ))| :=
    abs_pos.mpr (sub_ne_zero.mpr (Ne.symm (int_cast_ne_half _)))
  obtain ⟨η, _, hnear⟩ := h hpos
  exact (lt_irrefl _) (hnear (1 / 2) (Set.mem_univ _)).1

def family : Registration arena (type_of% @almostPeriods_localize) where
  actual := realize (signature (ℝ) (Set ℝ))
    (fun _ _ x => almostPeriods x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@almostPeriods_localize, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe almostPeriods_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@almostPeriods_localize) (Realization (signature (ℝ) (Set ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.almostPeriods_localize.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation.AlmostPeriodsLocalize.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (ℝ) (Set ℝ))
    (fun _ _ x => almostPeriods x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineTranslation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AlmostPeriodsLocalize

namespace InclusionLengthsNonempty

def arena : Arena where
  signature := (signature (ℝ) (Set ℝ))
  Law r := ∀ {ε : ℝ}, 0 < ε → (r.readout () () ε).Nonempty

private def bad : Realization arena.signature :=
  realize (signature (ℝ) (Set ℝ)) (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  obtain ⟨L, hL⟩ := h zero_lt_one
  exact hL

def family : Registration arena (type_of% @inclusionLengths_nonempty) where
  actual := realize (signature (ℝ) (Set ℝ))
    (fun _ _ x => inclusionLengths x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@inclusionLengths_nonempty, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe inclusionLengths_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@inclusionLengths_nonempty) (Realization (signature (ℝ) (Set ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.inclusionLengths_nonempty.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation.InclusionLengthsNonempty.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (ℝ) (Set ℝ))
    (fun _ _ x => inclusionLengths x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineTranslation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InclusionLengthsNonempty

end Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation
