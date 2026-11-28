import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.AlphaGeometry.FourthRootSpectralMonotonicity

/-! Owner-side observations for fourth-root spectral comparisons. -/

namespace Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralMonotonicity

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer
open _root_.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralMonotonicity
open _root_.D5.S3.Geometry.AlphaGeometry.MajorizationTransfer.FiniteVector (IsTTransform)
open LeanInformationAudit

noncomputable section

private abbrev PairParams := Σ m : ℕ, Σ _z : Fin m → ℝ, Σ _a : ℝ, ℝ

private def twoMasses (i : Fin 2) : ℝ := if i = 0 then 2 else 1

private theorem twoMasses_pos : ∀ i, 0 < twoMasses i := by
  intro i
  unfold twoMasses
  split <;> norm_num

namespace HalfInterval

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  PairParams (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p t => pairRatio p.2.1 (p.2.2.1 - t) (p.2.2.2 + t))
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ {m : ℕ} (z : Fin m → ℝ), (∀ i, 0 ≤ z i) →
    ∀ {a b : ℝ}, 0 < b → b < a →
    StrictMonoOn (fun t => O.readout () ⟨m, z, a, b⟩ t) (Set.Icc 0 ((a - b) / 2))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hmono := @h 0 Fin.elim0 (fun i => Fin.elim0 i) 2 1 (by norm_num) (by norm_num)
  have hl := hmono (show (0 : ℝ) ∈ Set.Icc 0 ((2 - 1) / 2) by norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 ((2 - 1) / 2) by norm_num) (by norm_num)
  exact (lt_irrefl (0 : ℝ)) hl

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨0, Fin.elim0, 2, 1⟩, 0, 1 / 2, ?_⟩
  have hmono := pairRatio_strictMonoOn (a := 2) (b := 1)
    (Fin.elim0 : Fin 0 → ℝ) (fun i => Fin.elim0 i) (by norm_num) (by norm_num)
  exact (hmono (show (0 : ℝ) ∈ Set.Icc 0 ((2 - 1) / 2) by norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 ((2 - 1) / 2) by norm_num) (by norm_num)).ne

def family : Registration arena (type_of% @pairRatio_strictMonoOn) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pairRatio_strictMonoOn, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@pairRatio_strictMonoOn) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralMonotonicity.HalfInterval.unit
  realizationName := `Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralMonotonicity.HalfInterval.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p t => pairRatio p.2.1 (p.2.2.1 - t) (p.2.2.2 + t))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AlphaGeometry.FourthRootSpectralMonotonicity
    definition := none
    coordinates := #[0, 1, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HalfInterval

namespace PairMix

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  PairParams (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p w => pairRatio p.2.1
    ((1 - w) * p.2.2.1 + w * p.2.2.2) ((1 - w) * p.2.2.2 + w * p.2.2.1))
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p _ => pairRatio p.2.1 p.2.2.1 p.2.2.2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ {m : ℕ} (z : Fin m → ℝ), (∀ i, 0 ≤ z i) →
    ∀ {a b w : ℝ}, 0 < b → b < a → 0 < w → w < 1 →
    pairRatio z a b < O.readout () ⟨m, z, a, b⟩ w

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hl := @h 0 Fin.elim0 (fun i => Fin.elim0 i) 2 1 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (lt_irrefl _) hl

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨0, Fin.elim0, 2, 1⟩, 0, 1 / 2, ?_⟩
  change pairRatio (Fin.elim0 : Fin 0 → ℝ) ((1 - 0) * 2 + 0 * 1) ((1 - 0) * 1 + 0 * 2) ≠ _
  simp only [sub_zero, one_mul, zero_mul, add_zero]
  exact (pairRatio_strict_mix (a := 2) (b := 1) (w := 1 / 2)
    (Fin.elim0 : Fin 0 → ℝ) (fun i => Fin.elim0 i) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).ne

def family : Registration arena (type_of% @pairRatio_strict_mix) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pairRatio_strict_mix, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@pairRatio_strict_mix) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralMonotonicity.PairMix.unit
  realizationName := `Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralMonotonicity.PairMix.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p w => pairRatio p.2.1
      ((1 - w) * p.2.2.1 + w * p.2.2.2) ((1 - w) * p.2.2.2 + w * p.2.2.1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AlphaGeometry.FourthRootSpectralMonotonicity
    definition := none
    coordinates := #[0, 1, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PairMix

namespace VectorMix

abbrev Parameters := Σ n : ℕ, Σ _p : Fin n → ℝ, Σ _i : Fin n, Fin n

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  Parameters (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p w => spectralRatio
    ((1 - w) • p.2.1 + w • (p.2.1 ∘ Equiv.swap p.2.2.1 p.2.2.2)))
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p _ => spectralRatio p.2.1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ {n : ℕ} (p : Fin n → ℝ), (∀ k, 0 < p k) →
    ∀ (i j : Fin n), p i ≠ p j → ∀ {w : ℝ}, 0 < w → w < 1 →
    spectralRatio p < O.readout () ⟨n, p, i, j⟩ w

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hl := @h 2 twoMasses twoMasses_pos 0 1 (by norm_num [twoMasses]) (1 / 2)
    (by norm_num) (by norm_num)
  exact (lt_irrefl _) hl

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨2, twoMasses, 0, 1⟩, 0, 1 / 2, ?_⟩
  change spectralRatio ((1 - (0 : ℝ)) • twoMasses +
    (0 : ℝ) • (twoMasses ∘ Equiv.swap 0 1)) ≠ _
  simp only [sub_zero, one_smul, zero_smul, add_zero]
  exact (spectralRatio_strict_mix (w := 1 / 2) twoMasses twoMasses_pos 0 1
    (by norm_num [twoMasses]) (by norm_num) (by norm_num)).ne

def family : Registration arena (type_of% @spectralRatio_strict_mix) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spectralRatio_strict_mix, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@spectralRatio_strict_mix) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralMonotonicity.VectorMix.unit
  realizationName := `Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralMonotonicity.VectorMix.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p w => spectralRatio
      ((1 - w) • p.2.1 + w • (p.2.1 ∘ Equiv.swap p.2.2.1 p.2.2.2)))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AlphaGeometry.FourthRootSpectralMonotonicity
    definition := none
    coordinates := #[0, 1, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end VectorMix

namespace Chain

abbrev Parameters := Σ n : ℕ, Fin n → ℝ

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  Parameters (fun p => Fin p.1 → ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ q => spectralRatio q) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p _ => spectralRatio p.2 - 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ {n : ℕ} {p q : Fin n → ℝ},
    Relation.ReflTransGen (fun a b : Fin n → ℝ =>
      IsTTransform a b ∧ (∀ k, 0 < a k) ∧ (∀ k, 0 < b k)) p q →
    spectralRatio p ≤ O.readout () ⟨n, p⟩ q ∧
      (spectralRatio p = spectralRatio q ↔ ∃ π : Equiv.Perm (Fin n), q = p ∘ π)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hl := (@h 2 twoMasses twoMasses Relation.ReflTransGen.refl).1
  change spectralRatio twoMasses ≤ spectralRatio twoMasses - 1 at hl
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨2, twoMasses⟩, twoMasses, (1 - (1 / 2 : ℝ)) • twoMasses +
    (1 / 2 : ℝ) • (twoMasses ∘ Equiv.swap 0 1), ?_⟩
  exact (spectralRatio_strict_mix (w := 1 / 2) twoMasses twoMasses_pos 0 1
    (by norm_num [twoMasses]) (by norm_num) (by norm_num)).ne

def family : Registration arena (type_of% @spectralRatio_chain) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spectralRatio_chain, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@spectralRatio_chain) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralMonotonicity.Chain.unit
  realizationName := `Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralMonotonicity.Chain.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ q => spectralRatio q)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AlphaGeometry.FourthRootSpectralMonotonicity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Chain

end
end Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralMonotonicity
