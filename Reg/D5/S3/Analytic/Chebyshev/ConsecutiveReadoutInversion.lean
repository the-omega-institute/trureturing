import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Analytic.Chebyshev.ConsecutiveReadoutInversion

/-! The observation at parameter `n` and state `x` is the complete four-reading block.
Replacing that observation by a constant block defeats each registered law. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Analytic.Chebyshev.ConsecutiveReadoutInversion
open LeanInformationAudit

namespace Reg.D5.S3.Analytic.Chebyshev.ConsecutiveReadoutInversion

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℝ) (fun _ => Fin 4 → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ n x => block n x) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨0, 0, 1, ?_⟩
  intro h
  have h' := congrFun h 1
  change reading 1 0 = reading 1 1 at h'
  norm_num [reading, Polynomial.Chebyshev.T_one] at h'

private theorem floor_pos : 0 < pivotFloor 0 := by
  unfold pivotFloor halfSpacing
  norm_num

namespace SharpFloor

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (x : ℝ) (_ : |x| ≤ 1),
    let r := R.readout () n x
    pivotFloor n ≤ pivotMagnitude r ∧
      (pivotMagnitude r = pivotFloor n ↔ |x| = Real.cos (2 * halfSpacing n))

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hb := (h 0 0 (by norm_num)).1
  change pivotFloor 0 ≤ max |(0 : ℝ)| |(0 : ℝ)| at hb
  simp at hb
  exact floor_pos.not_ge hb

def source : Registration arena (type_of% @sharp_pivot_floor) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_pivot_floor, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_pivot_floor) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Chebyshev.ConsecutiveReadoutInversion.SharpFloor.unit
  realizationName := `Reg.D5.S3.Analytic.Chebyshev.ConsecutiveReadoutInversion.SharpFloor.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n x => block n x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Chebyshev.ConsecutiveReadoutInversion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SharpFloor

namespace Noise

private def constantAtOne : Realization signature :=
  realize signature (fun _ n _ => block n 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (x E : ℝ) (r : Fin 4 → ℝ)
    (_ : |x| ≤ 1),
    let s := R.readout () n x
    (∀ i, |r i - s i| ≤ E) →
      pivotMagnitude s - E ≤ pivotMagnitude r ∧
      (0 < pivotMagnitude r →
        |estimate r - x| ≤ (1 + |x|) * E / pivotMagnitude r ∧
        |min 1 (max (-1) (estimate r)) - x| ≤ (1 + |x|) * E / pivotMagnitude r) ∧
      (E < pivotMagnitude s →
        |estimate r - x| ≤ (1 + |x|) * E / (pivotMagnitude s - E) ∧
        |min 1 (max (-1) (estimate r)) - x| ≤ (1 + |x|) * E / (pivotMagnitude s - E)) ∧
      (E < pivotFloor n →
        pivotFloor n - E ≤ pivotMagnitude r ∧
        |estimate r - x| ≤ (1 + |x|) * E / (pivotFloor n - E) ∧
        |min 1 (max (-1) (estimate r)) - x| ≤ (1 + |x|) * E / (pivotFloor n - E))

private theorem intervention_fails : ¬ arena.Law constantAtOne := by
  intro h
  have hp := floor_pos.trans_le (sharp_pivot_floor 0 1 (by norm_num)).1
  have hb := ((h 0 0 0 (block 0 1) (by norm_num) (by
    intro i
    change |block 0 1 i - block 0 1 i| ≤ 0
    simp)).2.1 hp).1
  rw [(reconstruct 0 1 (by norm_num)).1] at hb
  norm_num at hb

def source : Registration arena (type_of% @measured_pivot_stability) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@measured_pivot_stability, constantAtOne, intervention_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual constantAtOne intervention_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@measured_pivot_stability) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Chebyshev.ConsecutiveReadoutInversion.Noise.unit
  realizationName := `Reg.D5.S3.Analytic.Chebyshev.ConsecutiveReadoutInversion.Noise.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n x => block n x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Chebyshev.ConsecutiveReadoutInversion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Noise

namespace Reconstruction

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (x : ℝ) (_ : |x| ≤ 1),
    let r := R.readout () n x
    estimate r = x ∧ 0 < r 1 ^ 2 + r 2 ^ 2 ∧
      (r 1 * (r 0 + r 2) + r 2 * (r 1 + r 3)) / (2 * (r 1 ^ 2 + r 2 ^ 2)) = x

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hb := (h 0 0 (by norm_num)).2.1
  change (0 : ℝ) < 0 ^ 2 + 0 ^ 2 at hb
  norm_num at hb

def source : Registration arena (type_of% @reconstruct) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reconstruct, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reconstruct) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Chebyshev.ConsecutiveReadoutInversion.Reconstruction.unit
  realizationName := `Reg.D5.S3.Analytic.Chebyshev.ConsecutiveReadoutInversion.Reconstruction.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n x => block n x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Chebyshev.ConsecutiveReadoutInversion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reconstruction

namespace ExactPair

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (x y E : ℝ) (_ : |x| ≤ 1) (_ : |y| ≤ 1)
    (_ : ∀ i, |R.readout () n x i - block n y i| ≤ E),
    |x - y| ≤ (1 + min |x| |y|) * E / pivotFloor n ∧
      |x - y| ≤ min ((1 + |y|) * E / pivotMagnitude (R.readout () n x))
        ((1 + |x|) * E / pivotMagnitude (block n y))

private def constantAtOne : Realization signature :=
  realize signature (fun _ n _ => block n 1) (fun e => nomatch e)

private theorem intervention_fails : ¬ arena.Law constantAtOne := by
  intro h
  have hb := (h 0 0 1 0 (by norm_num) (by norm_num) (by
    intro i
    change |block 0 1 i - block 0 1 i| ≤ 0
    simp)).1
  norm_num at hb

def source : Registration arena (type_of% @exact_pair_stability) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exact_pair_stability, constantAtOne, intervention_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual constantAtOne intervention_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exact_pair_stability) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Chebyshev.ConsecutiveReadoutInversion.ExactPair.unit
  realizationName := `Reg.D5.S3.Analytic.Chebyshev.ConsecutiveReadoutInversion.ExactPair.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n x => block n x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Chebyshev.ConsecutiveReadoutInversion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "domain", "body", "fn", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExactPair

namespace Triple

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (x y : ℝ) (_ : |x| ≤ 1) (_ : |y| ≤ 1),
    (∀ i : Fin 3, R.readout () n x (Fin.castLE (by decide) i) =
      block n y (Fin.castLE (by decide) i)) ↔
      x = y ∨ (Odd (n + 1) ∧ y = -x ∧ block n x 1 = 0)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hb := (h 0 1 1 (by norm_num) (by norm_num)).mpr (.inl rfl) 0
  change (0 : ℝ) = reading 0 1 at hb
  norm_num [reading, Polynomial.Chebyshev.T_eval_one] at hb

def source : Registration arena (type_of% @triple_collision_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@triple_collision_iff, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@triple_collision_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Chebyshev.ConsecutiveReadoutInversion.Triple.unit
  realizationName := `Reg.D5.S3.Analytic.Chebyshev.ConsecutiveReadoutInversion.Triple.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n x => block n x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Chebyshev.ConsecutiveReadoutInversion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "fn", "arg", "fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Triple

end Reg.D5.S3.Analytic.Chebyshev.ConsecutiveReadoutInversion
