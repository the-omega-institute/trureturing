import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer

/-! Owner-side observations for the fourth-root spectral transfer. -/
namespace Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer
open LeanInformationAudit

noncomputable section

abbrev Parameters := Σ m : ℕ, Σ _z : Fin m → ℝ, ℝ

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p x => transferPolynomial p.2.1 x p.2.2) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ {m : ℕ}, 0 < m → ∀ (z : Fin m → ℝ) {x y : ℝ},
    0 ≤ x → 0 ≤ y → (∀ i, 0 ≤ z i) →
    12 * (x ^ 17 + y ^ 17) + 36 * x ^ 2 * y ^ 2 * (x + y) *
      (∑ i, z i ^ 8 * (x * y - z i ^ 2) ^ 2) ≤ O.readout () ⟨m, z, y⟩ x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := @h 1 (by decide) (fun _ => 0) 1 0 (by norm_num) le_rfl (fun _ => le_rfl)
  change 12 * ((1 : ℝ) ^ 17 + 0 ^ 17) + 36 * 1 ^ 2 * 0 ^ 2 * (1 + 0) *
    (∑ _ : Fin 1, (0 : ℝ) ^ 8 * (1 * 0 - 0 ^ 2) ^ 2) ≤ 0 at hzero
  norm_num at hzero

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨1, (fun _ => 0), 0⟩, 0, 1, ?_⟩
  change transferPolynomial (fun _ : Fin 1 => 0) 0 0 ≠
    transferPolynomial (fun _ : Fin 1 => 0) 1 0
  rw [transferPolynomial_zero_rest, transferPolynomial_zero_rest]
  norm_num

def family : Registration arena (type_of% @transferPolynomial_lower_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@transferPolynomial_lower_bound, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@transferPolynomial_lower_bound) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer.unit
  realizationName := `Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => transferPolynomial p.2.1 x p.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer
    definition := none
    coordinates := #[0, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


namespace QubitMix

abbrev Parameters := Σ _z : Fin 0 → ℝ, Σ _a : ℝ, ℝ

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  Parameters (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p w => pairRatio p.1
    ((1 - w) * p.2.1 + w * p.2.2) ((1 - w) * p.2.2 + w * p.2.1)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p _ => pairRatio p.1 p.2.1 p.2.2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ (z : Fin 0 → ℝ) {a b w : ℝ}, 0 < b → b < a → 0 < w → w < 1 →
    pairRatio z a b < O.readout () ⟨z, a, b⟩ w

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (lt_irrefl _) (@h Fin.elim0 2 1 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨Fin.elim0, 2, 1⟩, 0, 1 / 2, ?_⟩
  change pairRatio (Fin.elim0 : Fin 0 → ℝ) ((1 - 0) * 2 + 0 * 1) ((1 - 0) * 1 + 0 * 2) ≠ _
  simp only [sub_zero, one_mul, zero_mul, add_zero]
  exact (qubit_strict_mix (a := 2) (b := 1) (w := 1 / 2) Fin.elim0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).ne

def family : Registration arena (type_of% @qubit_strict_mix) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@qubit_strict_mix, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@qubit_strict_mix) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer.QubitMix.unit
  realizationName := `Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer.QubitMix.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p w => pairRatio p.1
    ((1 - w) * p.2.1 + w * p.2.2) ((1 - w) * p.2.2 + w * p.2.1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end QubitMix

namespace QubitPositive

abbrev Parameters := Σ _z : Fin 0 → ℝ, ℝ

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  Parameters (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p x => transferPolynomial p.1 x p.2) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ (z : Fin 0 → ℝ) {x y : ℝ}, 0 < x → 0 < y →
    0 < O.readout () ⟨z, y⟩ x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (lt_irrefl _) (@h Fin.elim0 1 1 (by norm_num) (by norm_num))

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨(fun _ => 0), 0⟩, 0, 1, ?_⟩
  change transferPolynomial (fun _ : Fin 0 => 0) 0 0 ≠
    transferPolynomial (fun _ : Fin 0 => 0) 1 0
  rw [transferPolynomial_zero_rest, transferPolynomial_zero_rest]
  norm_num

def family : Registration arena (type_of% @qubitPolynomial_pos) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@qubitPolynomial_pos, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@qubitPolynomial_pos) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer.QubitPositive.unit
  realizationName :=
    `Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer.QubitPositive.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => transferPolynomial p.1 x p.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end QubitPositive

namespace ZeroRest

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  ℕ (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ m x => transferPolynomial (fun _ : Fin m => 0) x 0)
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ (m : ℕ) (x : ℝ), O.readout () m x = (8 * (m : ℝ) + 4) * x ^ 17

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero : (0 : ℝ) = (8 * (1 : ℕ) + 4 : ℝ) * 1 ^ 17 := h 1 1
  norm_num at hzero

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨1, 0, 1, ?_⟩
  change transferPolynomial (fun _ : Fin 1 => 0) 0 0 ≠
    transferPolynomial (fun _ : Fin 1 => 0) 1 0
  rw [transferPolynomial_zero_rest, transferPolynomial_zero_rest]
  norm_num

def family : Registration arena (type_of% @transferPolynomial_zero_rest) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@transferPolynomial_zero_rest, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@transferPolynomial_zero_rest) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer.ZeroRest.unit
  realizationName := `Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer.ZeroRest.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ m x =>
    transferPolynomial (fun _ : Fin m => 0) x 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ZeroRest

namespace PairDerivative

abbrev Parameters := Σ m : ℕ, Σ _z : Fin m → ℝ, Σ _a : ℝ, ℝ

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  Parameters (fun _ => ℝ) (fun _ => ℝ)

private def slope {m : ℕ} (z : Fin m → ℝ) (a b t : ℝ) : ℝ :=
  let x := fourthRoot (a - t)
  let y := fourthRoot (b + t)
  (x - y) * transferPolynomial z x y / (64 * x ^ 3 * y ^ 3 * moment z x y 6 ^ 3)

def actual : Realization signature :=
  realize signature (fun _ p t => slope p.2.1 p.2.2.1 p.2.2.2 t) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ {m : ℕ} (z : Fin m → ℝ) {a b t : ℝ}, 0 < a - t → 0 < b + t →
    let _x := fourthRoot (a - t)
    let _y := fourthRoot (b + t)
    HasDerivAt (fun u => pairRatio z (a - u) (b + u)) (O.readout () ⟨m, z, a, b⟩ t) t

private theorem slope_start_pos : 0 < slope (Fin.elim0 : Fin 0 → ℝ) 2 1 0 := by
  have hx : 0 < fourthRoot (2 - 0) := Real.rpow_pos_of_pos (by norm_num) _
  have hy : 0 < fourthRoot (1 + 0) := Real.rpow_pos_of_pos (by norm_num) _
  have hxy : fourthRoot (1 + 0) < fourthRoot (2 - 0) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  unfold slope
  apply div_pos (mul_pos (sub_pos.mpr hxy) (qubitPolynomial_pos Fin.elim0 hx hy))
  simp only [moment, Fin.sum_univ_zero, add_zero]
  have hy' : 0 < fourthRoot 1 := by simpa only [add_zero] using hy
  exact mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hx 3)) (pow_pos hy' 3))
    (pow_pos (add_pos (pow_pos hx 6) (pow_pos hy' 6)) 3)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := @h 0 Fin.elim0 2 1 0 (by norm_num) (by norm_num)
  have hactual := pairRatio_hasDerivAt (a := 2) (b := 1) (t := 0)
    (Fin.elim0 : Fin 0 → ℝ) (by norm_num) (by norm_num)
  have heq : slope (Fin.elim0 : Fin 0 → ℝ) 2 1 0 = 0 := hactual.unique hzero
  exact slope_start_pos.ne' heq

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨0, Fin.elim0, 2, 1⟩, 0, 1 / 2, ?_⟩
  change slope (Fin.elim0 : Fin 0 → ℝ) 2 1 0 ≠ slope (Fin.elim0 : Fin 0 → ℝ) 2 1 (1 / 2)
  have hmid : slope (Fin.elim0 : Fin 0 → ℝ) 2 1 (1 / 2) = 0 := by
    rw [slope, show (2 : ℝ) - 1 / 2 = 1 + 1 / 2 by norm_num, sub_self, zero_mul, zero_div]
  rw [hmid]
  exact slope_start_pos.ne'

def family : Registration arena (type_of% @pairRatio_hasDerivAt) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pairRatio_hasDerivAt, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@pairRatio_hasDerivAt) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer.PairDerivative.unit
  realizationName :=
    `Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer.PairDerivative.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p t => slope p.2.1 p.2.2.1 p.2.2.2 t)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PairDerivative

end
end Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer
