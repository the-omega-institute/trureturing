import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Fourier.GoldenInclusion.CosineLocalModel
import Reg.Support.SingleDependentReadout

/-! Source-bound observations for the golden cosine local model. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set LeanInformationAudit
open _root_.D5.S3.Fourier.GoldenInclusion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support

namespace Reg.D5.S3.Fourier.GoldenInclusion.CosineLocalModel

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

private theorem cosineDefect_zero : cosineDefect 0 = 0 :=
  (cosineDefect_eq_zero_iff 0).2 ⟨0, 0, by simp [Prod.zero_eq_mk]⟩

private theorem cosineDefect_dependence : ∃ x y, cosineDefect x ≠ cosineDefect y := by
  refine ⟨(1 / 2, 0), 0, fun he => ?_⟩
  obtain ⟨n, _, hn⟩ := (cosineDefect_eq_zero_iff (1 / 2, 0)).mp
    (he.trans cosineDefect_zero)
  exact int_cast_ne_half n (congrArg Prod.fst hn).symm

private theorem norm_positive : 0 < cosineDirectionalNorm (1, 0) := by
  have hb := cosineDirectionalNorm_coercive (1, 0)
  have hn : 0 < ‖((1, 0) : ℝ × ℝ)‖ := norm_pos_iff.mpr (by simp [Prod.zero_eq_mk])
  exact (mul_pos (by positivity) hn).trans_le hb

private theorem norm_dependence : ∃ x y, cosineDirectionalNorm x ≠ cosineDirectionalNorm y :=
  ⟨(1, 0), 0, fun he => norm_positive.ne' (he.trans (map_zero _))⟩

private abbrev derivativeSignature :=
  SingleDependentReadout.signature Torus (fun _ => ℝ × ℝ) (fun _ => ℝ)

private theorem derivative_dependence :
    ObservationalDependence derivativeSignature
      (realize derivativeSignature
        (fun _ z h => cosineDirectionalDerivative z h) (fun e => nomatch e)) := by
  intro _
  have h : ∃ z : Torus, cosineDirectionalDerivative z (1, 0) ≠ 0 := by
    by_contra! hz
    exact norm_positive.ne' (by simp [cosineDirectionalNorm_eq_iSup, hz])
  obtain ⟨z, hz⟩ := h
  exact ⟨z, (1, 0), 0, fun he => hz (he.trans (map_zero _))⟩

private theorem translationError_dependence : ∃ x y, translationError x ≠ translationError y :=
  ⟨1, 0, fun h => one_ne_zero
    ((translationError_eq_zero_iff 1).1 (h.trans ((translationError_eq_zero_iff 0).2 rfl)))⟩

namespace TranslationErrorEqCosineDefect

def arena : Arena where
  signature := (signature (ℝ) (ℝ))
  Law r := ∀ τ : ℝ, r.readout () () τ = cosineDefect (τ, φ * τ)

private def bad : Realization arena.signature :=
  realize (signature (ℝ) (ℝ)) (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  exact one_ne_zero ((h 0).trans (by simpa [Prod.zero_eq_mk] using cosineDefect_zero))

def family : Registration arena (type_of% @translationError_eq_cosineDefect) where
  actual := realize (signature (ℝ) (ℝ))
    (fun _ _ x => translationError x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@translationError_eq_cosineDefect, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe translationError_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@translationError_eq_cosineDefect) (Realization (signature (ℝ) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.translationError_eq_cosineDefect.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineLocalModel.TranslationErrorEqCosineDefect.family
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
    owner := `D5.S3.Fourier.GoldenInclusion.CosineLocalModel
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

end TranslationErrorEqCosineDefect

namespace CosineDefectEqZeroIff

def arena : Arena where
  signature := (signature (ℝ × ℝ) (ℝ))
  Law r := ∀ h : ℝ × ℝ, r.readout () () h = 0 ↔ ∃ n m : ℤ, h = (↑n, ↑m)

private def bad : Realization arena.signature :=
  realize (signature (ℝ × ℝ) (ℝ)) (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  exact one_ne_zero ((h 0).mpr ⟨0, 0, by simp [Prod.zero_eq_mk]⟩)

def family : Registration arena (type_of% @cosineDefect_eq_zero_iff) where
  actual := realize (signature (ℝ × ℝ) (ℝ))
    (fun _ _ x => cosineDefect x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@cosineDefect_eq_zero_iff, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe cosineDefect_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cosineDefect_eq_zero_iff) (Realization (signature (ℝ × ℝ) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.cosineDefect_eq_zero_iff.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineLocalModel.CosineDefectEqZeroIff.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (ℝ × ℝ) (ℝ))
    (fun _ _ x => cosineDefect x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineLocalModel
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

end CosineDefectEqZeroIff

namespace CosineDefectGapAwayFromLattice

def arena : Arena where
  signature := (signature (ℝ × ℝ) (ℝ))
  Law r := ∀ {δ : ℝ}, 0 < δ → ∃ η > 0, ∀ h : ℝ × ℝ,
      δ ≤ ‖(h.1 - ↑(round h.1), h.2 - ↑(round h.2))‖ → η < r.readout () () h

private def bad : Realization arena.signature :=
  realize (signature (ℝ × ℝ) (ℝ)) (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  let v : ℝ × ℝ := (1 / 2, 0)
  let δ := ‖(v.1 - ↑(round v.1), v.2 - ↑(round v.2))‖
  have hδ : 0 < δ := by
    apply norm_pos_iff.mpr
    intro hz
    have hfirst : (1 / 2 : ℝ) - ↑(round (1 / 2 : ℝ)) = 0 :=
      congrArg Prod.fst hz
    exact int_cast_ne_half _ (sub_eq_zero.mp hfirst).symm
  obtain ⟨η, hη, hnear⟩ := h hδ
  exact hη.not_gt (hnear v le_rfl)

def family : Registration arena (type_of% @cosineDefect_gap_away_from_lattice) where
  actual := realize (signature (ℝ × ℝ) (ℝ))
    (fun _ _ x => cosineDefect x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@cosineDefect_gap_away_from_lattice, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe cosineDefect_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cosineDefect_gap_away_from_lattice) (Realization (signature (ℝ × ℝ) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.cosineDefect_gap_away_from_lattice.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineLocalModel.CosineDefectGapAwayFromLattice.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (ℝ × ℝ) (ℝ))
    (fun _ _ x => cosineDefect x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineLocalModel
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CosineDefectGapAwayFromLattice

namespace HasDerivAtTorusCosineShift

def arena : Arena where
  signature := derivativeSignature
  Law r := ∀ (z : Torus) (h : ℝ × ℝ),
      HasDerivAt (fun t : ℝ => torusCosine (z + ((↑(t * h.1), ↑(t * h.2)) : Torus)))
        (r.readout () z h) 0

private def bad : Realization arena.signature :=
  realize derivativeSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  have he := (h 0 0).unique (hasDerivAt_torusCosine_shift 0 0)
  exact one_ne_zero (he.trans (map_zero _))

def family : Registration arena (type_of% @hasDerivAt_torusCosine_shift) where
  actual := realize derivativeSignature
    (fun _ z x => cosineDirectionalDerivative z x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@hasDerivAt_torusCosine_shift, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := derivative_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hasDerivAt_torusCosine_shift) (Realization derivativeSignature) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.hasDerivAt_torusCosine_shift.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineLocalModel.HasDerivAtTorusCosineShift.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize derivativeSignature
    (fun _ z x => cosineDirectionalDerivative z x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineLocalModel
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HasDerivAtTorusCosineShift

namespace CosineDirectionalNormEqISup

def arena : Arena where
  signature := (signature (ℝ × ℝ) (ℝ))
  Law r := ∀ h : ℝ × ℝ, r.readout () () h = ⨆ z : Torus, |cosineDirectionalDerivative z h|

private def bad : Realization arena.signature :=
  realize (signature (ℝ × ℝ) (ℝ)) (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  have he := (h 0).trans (cosineDirectionalNorm_eq_iSup 0).symm
  exact one_ne_zero (he.trans (map_zero _))

def family : Registration arena (type_of% @cosineDirectionalNorm_eq_iSup) where
  actual := realize (signature (ℝ × ℝ) (ℝ))
    (fun _ _ x => cosineDirectionalNorm x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@cosineDirectionalNorm_eq_iSup, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe norm_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cosineDirectionalNorm_eq_iSup) (Realization (signature (ℝ × ℝ) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.cosineDirectionalNorm_eq_iSup.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineLocalModel.CosineDirectionalNormEqISup.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (ℝ × ℝ) (ℝ))
    (fun _ _ x => cosineDirectionalNorm x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineLocalModel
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

end CosineDirectionalNormEqISup

namespace CosineDirectionalNormLe

def arena : Arena where
  signature := (signature (ℝ × ℝ) (ℝ))
  Law r := ∀ h : ℝ × ℝ, r.readout () () h ≤ 24 * Real.pi * ‖h‖

private def bad : Realization arena.signature :=
  realize (signature (ℝ × ℝ) (ℝ)) (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  have hzero := h 0
  norm_num [bad, realize] at hzero

def family : Registration arena (type_of% @cosineDirectionalNorm_le) where
  actual := realize (signature (ℝ × ℝ) (ℝ))
    (fun _ _ x => cosineDirectionalNorm x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@cosineDirectionalNorm_le, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe norm_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cosineDirectionalNorm_le) (Realization (signature (ℝ × ℝ) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.cosineDirectionalNorm_le.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineLocalModel.CosineDirectionalNormLe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (ℝ × ℝ) (ℝ))
    (fun _ _ x => cosineDirectionalNorm x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineLocalModel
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

end CosineDirectionalNormLe

namespace MaxLeCosineDirectionalNorm

def arena : Arena where
  signature := (signature (ℝ × ℝ) (ℝ))
  Law r := ∀ h : ℝ × ℝ, 8 * Real.pi * max |h.2| |h.1 + h.2| ≤ r.readout () () h

private def bad : Realization arena.signature :=
  realize (signature (ℝ × ℝ) (ℝ)) (fun _ _ _ => -1) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  have hzero := h 0
  norm_num [bad, realize] at hzero

def family : Registration arena (type_of% @max_le_cosineDirectionalNorm) where
  actual := realize (signature (ℝ × ℝ) (ℝ))
    (fun _ _ x => cosineDirectionalNorm x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@max_le_cosineDirectionalNorm, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe norm_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@max_le_cosineDirectionalNorm) (Realization (signature (ℝ × ℝ) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.max_le_cosineDirectionalNorm.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineLocalModel.MaxLeCosineDirectionalNorm.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (ℝ × ℝ) (ℝ))
    (fun _ _ x => cosineDirectionalNorm x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineLocalModel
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

end MaxLeCosineDirectionalNorm

namespace CosineDirectionalNormCoercive

def arena : Arena where
  signature := (signature (ℝ × ℝ) (ℝ))
  Law r := ∀ h : ℝ × ℝ, 4 * Real.pi * ‖h‖ ≤ r.readout () () h

private def bad : Realization arena.signature :=
  realize (signature (ℝ × ℝ) (ℝ)) (fun _ _ _ => -1) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  have hzero := h 0
  norm_num [bad, realize] at hzero

def family : Registration arena (type_of% @cosineDirectionalNorm_coercive) where
  actual := realize (signature (ℝ × ℝ) (ℝ))
    (fun _ _ x => cosineDirectionalNorm x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@cosineDirectionalNorm_coercive, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe norm_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cosineDirectionalNorm_coercive) (Realization (signature (ℝ × ℝ) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.cosineDirectionalNorm_coercive.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineLocalModel.CosineDirectionalNormCoercive.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (ℝ × ℝ) (ℝ))
    (fun _ _ x => cosineDirectionalNorm x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineLocalModel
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

end CosineDirectionalNormCoercive

namespace CosineDefectTaylorBound

def arena : Arena where
  signature := (signature (ℝ × ℝ) (ℝ))
  Law r := ∀ h : ℝ × ℝ,
      |cosineDefect h - r.readout () () h| ≤ (96 * Real.pi ^ 2) * ‖h‖ ^ 2

private def bad : Realization arena.signature :=
  realize (signature (ℝ × ℝ) (ℝ)) (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  have hzero := h 0
  norm_num [bad, realize, cosineDefect_zero] at hzero

def family : Registration arena (type_of% @cosineDefect_taylor_bound) where
  actual := realize (signature (ℝ × ℝ) (ℝ))
    (fun _ _ x => cosineDirectionalNorm x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@cosineDefect_taylor_bound, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe norm_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cosineDefect_taylor_bound) (Realization (signature (ℝ × ℝ) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.cosineDefect_taylor_bound.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineLocalModel.CosineDefectTaylorBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (ℝ × ℝ) (ℝ))
    (fun _ _ x => cosineDirectionalNorm x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineLocalModel
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CosineDefectTaylorBound

namespace CosineTransverseWindowSandwich

def arena : Arena where
  signature := (signature (ℝ × ℝ) (ℝ))
  Law r := ∃ s₀ κ A B ε₀ : ℝ, κ = r.readout () () (s₀, φ * s₀ + 1) ∧ 0 < κ ∧
      (∀ s : ℝ, κ ≤ cosineDirectionalNorm (s, φ * s + 1)) ∧
      0 < A ∧ 0 < B ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        (∀ n : ℤ,
          let δ := φ * (n : ℝ) - ↑(round (φ * (n : ℝ)))
          let τ := (n : ℝ) + s₀ * δ
          |δ| ≤ ε / κ - B * ε ^ 2 →
            translationError τ ≤ ε ∧ |τ - (n : ℝ)| ≤ A * ε ∧ round τ = n) ∧
        (∀ τ : ℝ, translationError τ ≤ ε →
          let n := round τ
          |τ - (n : ℝ)| ≤ A * ε ∧
            |φ * (n : ℝ) - ↑(round (φ * (n : ℝ)))| ≤ ε / κ + B * ε ^ 2)

private def bad : Realization arena.signature :=
  realize (signature (ℝ × ℝ) (ℝ)) (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law bad := by
  intro h
  obtain ⟨_, κ, _, _, _, hκ, hpos, _⟩ := h
  exact hpos.ne' hκ

def family : Registration arena (type_of% @cosine_transverse_window_sandwich) where
  actual := realize (signature (ℝ × ℝ) (ℝ))
    (fun _ _ x => cosineDirectionalNorm x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@cosine_transverse_window_sandwich, bad, rejected⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ bad rejected
  dependence := observe norm_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cosine_transverse_window_sandwich) (Realization (signature (ℝ × ℝ) (ℝ))) Unit Unit where
  unitName := `D5.S3.Fourier.GoldenInclusion.cosine_transverse_window_sandwich.__information_unit
  realizationName := `Reg.D5.S3.Fourier.GoldenInclusion.CosineLocalModel.CosineTransverseWindowSandwich.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature (ℝ × ℝ) (ℝ))
    (fun _ _ x => cosineDirectionalNorm x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.GoldenInclusion.CosineLocalModel
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CosineTransverseWindowSandwich

end Reg.D5.S3.Fourier.GoldenInclusion.CosineLocalModel
