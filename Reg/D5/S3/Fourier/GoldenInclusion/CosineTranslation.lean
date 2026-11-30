import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Fourier.GoldenInclusion.CosineTranslation
import Reg.Support.SingleDependentReadout

/-! Source-bound observations for the golden cosine translation laws. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Lean Set LeanInformationAudit
open _root_.D5.S3.Fourier.GoldenInclusion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support

namespace Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation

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

private theorem phase_at_zero : timePhase 0 = 0 := by
  simp [timePhase, Prod.zero_eq_mk]

private theorem torusCosine_zero : torusCosine 0 = 6 :=
  (torusCosine_eq_six_iff 0).2 rfl

private theorem torusDisplacement_zero : torusDisplacement 0 = 0 :=
  (torusDisplacement_eq_zero_iff 0).2 rfl

private theorem timePhase_dependence : ∃ x y, timePhase x ≠ timePhase y :=
  ⟨1 / 2, 0, by simpa only [phase_at_zero] using phaseHalf_ne_zero⟩

private theorem torusCosine_dependence : ∃ x y, torusCosine x ≠ torusCosine y :=
  ⟨phaseHalf, 0, fun h => phaseHalf_ne_zero
    ((torusCosine_eq_six_iff phaseHalf).1 (h.trans torusCosine_zero))⟩

private theorem torusDisplacement_dependence :
    ∃ x y, torusDisplacement x ≠ torusDisplacement y :=
  ⟨phaseHalf, 0, fun h => phaseHalf_ne_zero
    ((torusDisplacement_eq_zero_iff phaseHalf).1 (h.trans torusDisplacement_zero))⟩

private theorem cosineSum_dependence : ∃ x y, cosineSum x ≠ cosineSum y := by
  exact ⟨1 / 2, 0, by
    rw [cosineSum_eq_torusCosine, cosineSum_eq_torusCosine, phase_at_zero]
    exact fun h => phaseHalf_ne_zero
      ((torusCosine_eq_six_iff phaseHalf).1 (h.trans torusCosine_zero))⟩

private theorem translationError_dependence : ∃ x y, translationError x ≠ translationError y := by
  refine ⟨1 / 2, 0, fun h => phaseHalf_ne_zero ?_⟩
  rw [translationError_eq_torusDisplacement, translationError_eq_torusDisplacement,
    phase_at_zero, torusDisplacement_zero] at h
  exact (torusDisplacement_eq_zero_iff _).mp h

private theorem almostPeriods_neg_one : almostPeriods (-1) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro τ hτ
  have h := (mem_almostPeriods_iff (-1) τ).mp hτ
  linarith [torusDisplacement_nonneg (timePhase τ)]

private theorem almostPeriods_dependence : ∃ x y, almostPeriods x ≠ almostPeriods y := by
  refine ⟨-1, 0, fun h => ?_⟩
  have hm : (0 : ℝ) ∈ almostPeriods 0 :=
    (mem_almostPeriods_iff 0 0).mpr (by simp [phase_at_zero, torusDisplacement_zero])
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

private abbrev constantReadout {X Y : Type} (value : Y) : Realization (signature X Y) :=
  realize (signature X Y) (fun _ _ _ => value) (fun e => nomatch e)

private abbrev spikeReadout {X Y : Type} [DecidableEq X] (point : X) (atPoint elsewhere : Y) :
    Realization (signature X Y) :=
  realize (signature X Y) (fun _ _ x => if x = point then atPoint else elsewhere)
    (fun e => nomatch e)

-- The literal readouts reuse the empty-anchor matchers from the first intervention
-- at each signature. Those compiled names enter the binding fingerprint.
local macro "readout%" "(" X:term "," Y:term ")" f:term:max : term =>
  `(realize (signature ($X) ($Y)) (fun _ _ x => $f x) (fun e => nomatch e))

-- Emit literal registration fields for the binding decoder.
local macro "sourceAudit% " source:ident group:ident "(" arena:term "," family:term ")"
    observation:term:max "(" path:term "," functionOperand:term "," stateOperand:term ")" :
    term => do
  let owner := `D5.S3.Fourier.GoldenInclusion.CosineTranslation
  let unitName := `D5.S3.Fourier.GoldenInclusion ++ source.getId ++ `__information_unit
  let realizationName := `Reg ++ owner ++ group.getId ++ `family
  `({ unitName := $(Lean.quote unitName)
      realizationName := $(Lean.quote realizationName)
      realizationSource := none
      generated := false
      arena := .source ⟨$arena⟩
      objectArena := .source ⟨$arena⟩
      catalog := Lean.Name.anonymous
      localNames := false
      realization := .source $arena ⟨$family⟩
      correspondence := { stage := .evidence, objectStage := .evidence }
      bundleNonempty := .absent
      readout := some $observation
      variation := .absent
      sensitivity := .absent
      partialSensitivity := none
      escapeFrom := none
      sourceSelection := some {
        owner := $(Lean.quote owner)
        definition := none
        coordinates := #[]
        readouts := #[{
          path := $path
          stateBinder := 0
          functionOperand := $functionOperand
          stateOperand := $stateOperand
          booleanPredicate := false }] }
      continuation := .unknown
      familyRecord := none
      options := #[] })

namespace TimePhaseAdd

def arena : Arena where
  signature := (signature (ℝ) (Torus))
  Law r := ∀ t s : ℝ, r.readout () () (t + s) = timePhase t + timePhase s

private theorem rejected : ¬ arena.Law (constantReadout phaseHalf) := by
  intro h
  exact phaseHalf_ne_zero (by simpa [constantReadout, realize, phase_at_zero] using h 0 0)

def family : Registration arena (type_of% @timePhase_add) where
  actual := readout% (ℝ, Torus) timePhase
  bridge := Iff.rfl
  variation := ⟨@timePhase_add, _, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejected
  dependence := observe timePhase_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@timePhase_add) (Realization (signature (ℝ) (Torus))) Unit Unit :=
  sourceAudit% timePhase_add TimePhaseAdd (arena, family)
    (readout% (ℝ, Torus) timePhase)
    (#["body", "body", "fn", "arg"], false, (some #["arg"]))

end TimePhaseAdd

namespace ContinuousTorusCosine

def arena : Arena where
  signature := (signature (Torus) (ℝ))
  Law r := Continuous (r.readout () ())

private def bad : Realization arena.signature :=
  realize (signature (Torus) (ℝ)) (fun _ _ x => if x = 0 then (1 : ℝ) else 0) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  exact not_continuous_spike (0 : Torus) phaseHalf phaseHalf_ne_zero
    (by norm_num : (1 : ℝ) ≠ 0) h

def family : Registration arena (type_of% @continuous_torusCosine) where
  actual := readout% (Torus, ℝ) torusCosine
  bridge := Iff.rfl
  variation := ⟨@continuous_torusCosine, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe torusCosine_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@continuous_torusCosine) (Realization (signature (Torus) (ℝ))) Unit Unit :=
  sourceAudit% continuous_torusCosine ContinuousTorusCosine (arena, family)
    (readout% (Torus, ℝ) torusCosine)
    (#["arg"], true, none)

end ContinuousTorusCosine

namespace TorusCosineCoeEqProduct

def arena : Arena where
  signature := (signature (Torus) (ℝ))
  Law r := ∀ x y : ℝ, r.readout () () (↑x, ↑y) =
      8 * Real.cos (Real.pi * y) ^ 2 * Real.cos (Real.pi * (x + y)) ^ 2 - 2

private theorem rejected : ¬ arena.Law (constantReadout (0 : ℝ)) := by
  intro h
  have hzero := h 0 0
  norm_num [constantReadout, realize] at hzero

def family : Registration arena (type_of% @torusCosine_coe_eq_product) where
  actual := readout% (Torus, ℝ) torusCosine
  bridge := Iff.rfl
  variation := ⟨@torusCosine_coe_eq_product, _, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejected
  dependence := observe torusCosine_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@torusCosine_coe_eq_product) (Realization (signature (Torus) (ℝ))) Unit Unit :=
  sourceAudit% torusCosine_coe_eq_product TorusCosineCoeEqProduct (arena, family)
    (readout% (Torus, ℝ) torusCosine)
    (#["body", "body", "fn", "arg"], false, (some #["arg"]))

end TorusCosineCoeEqProduct

namespace TorusCosineCoeEqSum

def arena : Arena where
  signature := (signature (Torus) (ℝ))
  Law r := ∀ x y : ℝ, r.readout () () (↑x, ↑y) =
      Real.cos (2 * Real.pi * x) + 2 * Real.cos (2 * Real.pi * y) +
        2 * Real.cos (2 * Real.pi * (x + y)) + Real.cos (2 * Real.pi * (x + 2 * y))

private theorem rejected : ¬ arena.Law (constantReadout (0 : ℝ)) := by
  intro h
  have hzero := h 0 0
  norm_num [constantReadout, realize] at hzero

def family : Registration arena (type_of% @torusCosine_coe_eq_sum) where
  actual := readout% (Torus, ℝ) torusCosine
  bridge := Iff.rfl
  variation := ⟨@torusCosine_coe_eq_sum, _, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejected
  dependence := observe torusCosine_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@torusCosine_coe_eq_sum) (Realization (signature (Torus) (ℝ))) Unit Unit :=
  sourceAudit% torusCosine_coe_eq_sum TorusCosineCoeEqSum (arena, family)
    (readout% (Torus, ℝ) torusCosine)
    (#["body", "body", "fn", "arg"], false, (some #["arg"]))

end TorusCosineCoeEqSum

namespace CosineSumEqTorusCosine

def arena : Arena where
  signature := (signature (ℝ) (ℝ))
  Law r := ∀ t : ℝ, r.readout () () t = torusCosine (timePhase t)

private def bad : Realization arena.signature :=
  realize (signature (ℝ) (ℝ)) (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  exact (by norm_num : (0 : ℝ) ≠ 6) ((h 0).trans (by simpa [phase_at_zero] using torusCosine_zero))

def family : Registration arena (type_of% @cosineSum_eq_torusCosine) where
  actual := readout% (ℝ, ℝ) cosineSum
  bridge := Iff.rfl
  variation := ⟨@cosineSum_eq_torusCosine, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe cosineSum_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cosineSum_eq_torusCosine) (Realization (signature (ℝ) (ℝ))) Unit Unit :=
  sourceAudit% cosineSum_eq_torusCosine CosineSumEqTorusCosine (arena, family)
    (readout% (ℝ, ℝ) cosineSum)
    (#["body", "fn", "arg"], false, (some #["arg"]))

end CosineSumEqTorusCosine

namespace TorusCosineEqSixIff

def arena : Arena where
  signature := (signature (Torus) (ℝ))
  Law r := ∀ z : Torus, r.readout () () z = 6 ↔ z = 0

private theorem rejected : ¬ arena.Law (constantReadout (0 : ℝ)) := by
  intro h
  exact (by norm_num : (0 : ℝ) ≠ 6) ((h 0).mpr rfl)

def family : Registration arena (type_of% @torusCosine_eq_six_iff) where
  actual := readout% (Torus, ℝ) torusCosine
  bridge := Iff.rfl
  variation := ⟨@torusCosine_eq_six_iff, _, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejected
  dependence := observe torusCosine_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@torusCosine_eq_six_iff) (Realization (signature (Torus) (ℝ))) Unit Unit :=
  sourceAudit% torusCosine_eq_six_iff TorusCosineEqSixIff (arena, family)
    (readout% (Torus, ℝ) torusCosine)
    (#["body", "fn", "arg", "fn", "arg"], false, (some #["arg"]))

end TorusCosineEqSixIff

namespace LeTorusDisplacement

def arena : Arena where
  signature := (signature (Torus) (ℝ))
  Law r := ∀ h z : Torus, |torusCosine (z + h) - torusCosine z| ≤ r.readout () () h

private theorem rejected : ¬ arena.Law (constantReadout (-1 : ℝ)) := by
  intro h
  have hzero := h 0 0
  norm_num [constantReadout, realize] at hzero

def family : Registration arena (type_of% @le_torusDisplacement) where
  actual := readout% (Torus, ℝ) torusDisplacement
  bridge := Iff.rfl
  variation := ⟨@le_torusDisplacement, _, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejected
  dependence := observe torusDisplacement_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@le_torusDisplacement) (Realization (signature (Torus) (ℝ))) Unit Unit :=
  sourceAudit% le_torusDisplacement LeTorusDisplacement (arena, family)
    (readout% (Torus, ℝ) torusDisplacement)
    (#["body", "body", "arg"], false, (some #["arg"]))

end LeTorusDisplacement

namespace TorusDisplacementNonneg

def arena : Arena where
  signature := (signature (Torus) (ℝ))
  Law r := ∀ h : Torus, 0 ≤ r.readout () () h

private theorem rejected : ¬ arena.Law (constantReadout (-1 : ℝ)) := by
  intro h
  exact (by norm_num : ¬ (0 : ℝ) ≤ -1) (h 0)

def family : Registration arena (type_of% @torusDisplacement_nonneg) where
  actual := readout% (Torus, ℝ) torusDisplacement
  bridge := Iff.rfl
  variation := ⟨@torusDisplacement_nonneg, _, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejected
  dependence := observe torusDisplacement_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@torusDisplacement_nonneg) (Realization (signature (Torus) (ℝ))) Unit Unit :=
  sourceAudit% torusDisplacement_nonneg TorusDisplacementNonneg (arena, family)
    (readout% (Torus, ℝ) torusDisplacement)
    (#["body", "arg"], false, (some #["arg"]))

end TorusDisplacementNonneg

namespace TranslationErrorEqTorusDisplacement

def arena : Arena where
  signature := (signature (ℝ) (ℝ))
  Law r := ∀ τ : ℝ, r.readout () () τ = torusDisplacement (timePhase τ)

private theorem rejected : ¬ arena.Law (constantReadout (1 : ℝ)) := by
  intro h
  exact one_ne_zero ((h 0).trans (by simpa [phase_at_zero] using torusDisplacement_zero))

def family : Registration arena (type_of% @translationError_eq_torusDisplacement) where
  actual := readout% (ℝ, ℝ) translationError
  bridge := Iff.rfl
  variation := ⟨@translationError_eq_torusDisplacement, _, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejected
  dependence := observe translationError_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@translationError_eq_torusDisplacement) (Realization (signature (ℝ) (ℝ))) Unit Unit :=
  sourceAudit% translationError_eq_torusDisplacement TranslationErrorEqTorusDisplacement
    (arena, family)
    (readout% (ℝ, ℝ) translationError)
    (#["body", "fn", "arg"], false, (some #["arg"]))

end TranslationErrorEqTorusDisplacement

namespace ContinuousTorusDisplacement

def arena : Arena where
  signature := (signature (Torus) (ℝ))
  Law r := Continuous (r.readout () ())

private theorem rejected : ¬ arena.Law (spikeReadout (0 : Torus) (1 : ℝ) 0) := by
  intro h
  exact not_continuous_spike (0 : Torus) phaseHalf phaseHalf_ne_zero
    (by norm_num : (1 : ℝ) ≠ 0) h

def family : Registration arena (type_of% @continuous_torusDisplacement) where
  actual := readout% (Torus, ℝ) torusDisplacement
  bridge := Iff.rfl
  variation := ⟨@continuous_torusDisplacement, _, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejected
  dependence := observe torusDisplacement_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@continuous_torusDisplacement) (Realization (signature (Torus) (ℝ))) Unit Unit :=
  sourceAudit% continuous_torusDisplacement ContinuousTorusDisplacement (arena, family)
    (readout% (Torus, ℝ) torusDisplacement)
    (#["arg"], true, none)

end ContinuousTorusDisplacement

namespace TorusDisplacementEqZeroIff

def arena : Arena where
  signature := (signature (Torus) (ℝ))
  Law r := ∀ h : Torus, r.readout () () h = 0 ↔ h = 0

private theorem rejected : ¬ arena.Law (constantReadout (1 : ℝ)) := by
  intro h
  exact one_ne_zero ((h 0).mpr rfl)

def family : Registration arena (type_of% @torusDisplacement_eq_zero_iff) where
  actual := readout% (Torus, ℝ) torusDisplacement
  bridge := Iff.rfl
  variation := ⟨@torusDisplacement_eq_zero_iff, _, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejected
  dependence := observe torusDisplacement_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@torusDisplacement_eq_zero_iff) (Realization (signature (Torus) (ℝ))) Unit Unit :=
  sourceAudit% torusDisplacement_eq_zero_iff TorusDisplacementEqZeroIff (arena, family)
    (readout% (Torus, ℝ) torusDisplacement)
    (#["body", "fn", "arg", "fn", "arg"], false, (some #["arg"]))

end TorusDisplacementEqZeroIff

namespace TorusDisplacementCoeEqZeroIff

def arena : Arena where
  signature := (signature (Torus) (ℝ))
  Law r := ∀ x y : ℝ, r.readout () () (↑x, ↑y) = 0 ↔
      ∃ n m : ℤ, (n : ℝ) = x ∧ (m : ℝ) = y

private theorem rejected : ¬ arena.Law (constantReadout (1 : ℝ)) := by
  intro h
  exact one_ne_zero ((h 0 0).mpr ⟨0, 0, Int.cast_zero, Int.cast_zero⟩)

def family : Registration arena (type_of% @torusDisplacement_coe_eq_zero_iff) where
  actual := readout% (Torus, ℝ) torusDisplacement
  bridge := Iff.rfl
  variation := ⟨@torusDisplacement_coe_eq_zero_iff, _, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejected
  dependence := observe torusDisplacement_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@torusDisplacement_coe_eq_zero_iff) (Realization (signature (Torus) (ℝ))) Unit Unit :=
  sourceAudit% torusDisplacement_coe_eq_zero_iff TorusDisplacementCoeEqZeroIff (arena, family)
    (readout% (Torus, ℝ) torusDisplacement)
    (#["body", "body", "fn", "arg", "fn", "arg"], false, (some #["arg"]))

end TorusDisplacementCoeEqZeroIff

namespace TorusDisplacementLocalizes

def arena : Arena where
  signature := (signature (Torus) (ℝ))
  Law r := ∀ {δ : ℝ}, 0 < δ →
      ∃ η > 0, ∀ h : Torus, r.readout () () h ≤ η → dist h 0 < δ

private theorem rejected : ¬ arena.Law (constantReadout (0 : ℝ)) := by
  intro h
  obtain ⟨η, hη, hnear⟩ := h (dist_pos.mpr phaseHalf_ne_zero)
  exact (lt_irrefl _) (hnear phaseHalf hη.le)

def family : Registration arena (type_of% @torusDisplacement_localizes) where
  actual := readout% (Torus, ℝ) torusDisplacement
  bridge := Iff.rfl
  variation := ⟨@torusDisplacement_localizes, _, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejected
  dependence := observe torusDisplacement_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@torusDisplacement_localizes) (Realization (signature (Torus) (ℝ))) Unit Unit :=
  sourceAudit% torusDisplacement_localizes TorusDisplacementLocalizes (arena, family)
    (readout% (Torus, ℝ) torusDisplacement)
    (#["body", "body", "arg", "body", "arg", "body", "domain", "fn", "arg"],
      false, (some #["arg"]))

end TorusDisplacementLocalizes

namespace MemAlmostPeriodsIff

def arena : Arena where
  signature := (signature (ℝ) (Set ℝ))
  Law r := ∀ ε τ : ℝ, τ ∈ r.readout () () ε ↔ torusDisplacement (timePhase τ) ≤ ε

private def bad : Realization arena.signature :=
  realize (signature (ℝ) (Set ℝ)) (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  exact (h 0 0).mpr (by simp [phase_at_zero, torusDisplacement_zero])

def family : Registration arena (type_of% @mem_almostPeriods_iff) where
  actual := readout% (ℝ, Set ℝ) almostPeriods
  bridge := Iff.rfl
  variation := ⟨@mem_almostPeriods_iff, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe almostPeriods_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_almostPeriods_iff) (Realization (signature (ℝ) (Set ℝ))) Unit Unit :=
  sourceAudit% mem_almostPeriods_iff MemAlmostPeriodsIff (arena, family)
    (readout% (ℝ, Set ℝ) almostPeriods)
    (#["body", "body", "fn", "arg", "fn", "arg"], false, (some #["arg"]))

end MemAlmostPeriodsIff

namespace InclusionLengthsNonempty

def arena : Arena where
  signature := (signature (ℝ) (Set ℝ))
  Law r := ∀ {ε : ℝ}, 0 < ε → (r.readout () () ε).Nonempty

private theorem rejected : ¬ arena.Law (constantReadout (∅ : Set ℝ)) := by
  intro h
  obtain ⟨L, hL⟩ := h zero_lt_one
  exact hL

def family : Registration arena (type_of% @inclusionLengths_nonempty) where
  actual := readout% (ℝ, Set ℝ) inclusionLengths
  bridge := Iff.rfl
  variation := ⟨@inclusionLengths_nonempty, _, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejected
  dependence := observe inclusionLengths_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@inclusionLengths_nonempty) (Realization (signature (ℝ) (Set ℝ))) Unit Unit :=
  sourceAudit% inclusionLengths_nonempty InclusionLengthsNonempty (arena, family)
    (readout% (ℝ, Set ℝ) inclusionLengths)
    (#["body", "body", "arg"], false, (some #["arg"]))

end InclusionLengthsNonempty

end Reg.D5.S3.Fourier.GoldenInclusion.CosineTranslation
