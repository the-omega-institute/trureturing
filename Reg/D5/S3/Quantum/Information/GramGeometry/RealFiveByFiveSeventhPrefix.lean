import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix
import D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
import Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix

open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum (signature actual dependence)

noncomputable section

private abbrev Input := Fin 5
private abbrev RawGram := Matrix (Input × Input) (Input × Input) ℝ

namespace ConditionalRawPrefix7

open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix
  (raw_flat_five_by_five_prefix_seven_conditional)
open _root_.D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
  (sharp_normalized_flat_five_by_five_purity raw_spectrum_of_maximal_flat_purity)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (C : RawGram) (hC : C.PosSemidef)
    (_hflat : ∀ x y, productVector x y ⬝ᵥ (C *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)),
    R.readout () () (65 / 3)
      (∑ i : Fin 6, hC.isHermitian.eigenvalues₀ (Fin.castLE (by decide) i)) →
    (∑ i : Fin 7, hC.isHermitian.eigenvalues₀ (Fin.castLE (by decide) i)) < 574 / 25

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => True) (fun e => nomatch e)

/-- The maximal-purity Gram has seventh prefix 23 and rejects a premise that is always true. -/
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨B, hB, _, hflat, hpurity⟩ := sharp_normalized_flat_five_by_five_purity.1
  let C : RawGram := (25 : ℝ) • B
  have hC : C.PosSemidef := hB.smul (by norm_num)
  have hCflat (x y : Input → ℝ) :
      productVector x y ⬝ᵥ (C *ᵥ productVector x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    simp only [C, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hflat]
    ring
  have h7 : (∑ i : Fin 7, hC.isHermitian.eigenvalues₀ (Fin.castLE (by decide) i)) = 23 := by
    calc
      _ = ∑ i : Fin 7, (([5, 4, 4, 4, 2, 2, 2, 2] : List ℝ)[(i : ℕ)]?).getD 0 := by
        apply Finset.sum_congr rfl
        intro i _
        exact raw_spectrum_of_maximal_flat_purity B hB hflat hpurity (Fin.castLE (by decide) i)
      _ = 23 := by norm_num [Fin.sum_univ_succ]
  have hlt := h C hC hCflat trivial
  rw [h7] at hlt
  norm_num at hlt

def source : Registration arena (type_of% @raw_flat_five_by_five_prefix_seven_conditional) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨raw_flat_five_by_five_prefix_seven_conditional, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@raw_flat_five_by_five_prefix_seven_conditional) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix.raw_flat_five_by_five_prefix_seven_conditional.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix.ConditionalRawPrefix7.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "domain", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end ConditionalRawPrefix7

namespace JointRawPrefix6

open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix
  (raw_flat_five_by_five_prefix_six_joint)
open _root_.Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum.ImprovedRawPrefix6
  (identity_flat)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (C : RawGram) (hC : C.PosSemidef)
    (_hflat : ∀ x y, productVector x y ⬝ᵥ (C *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)),
    R.readout () () (∑ i : Fin 6, hC.isHermitian.eigenvalues₀ (Fin.castLE (by decide) i))
      ((1001 + 60 * Real.sqrt 2) / 50)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h 1 Matrix.PosSemidef.one identity_flat

def source : Registration arena (type_of% @raw_flat_five_by_five_prefix_six_joint) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨raw_flat_five_by_five_prefix_six_joint, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@raw_flat_five_by_five_prefix_six_joint) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix.raw_flat_five_by_five_prefix_six_joint.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix.JointRawPrefix6.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end JointRawPrefix6

namespace RationalRawPrefix6

open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix
  (raw_flat_five_by_five_prefix_six_rational)
open _root_.Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum.ImprovedRawPrefix6
  (identity_flat)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (C : RawGram) (hC : C.PosSemidef)
    (_hflat : ∀ x y, productVector x y ⬝ᵥ (C *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)),
    R.readout () () (∑ i : Fin 6, hC.isHermitian.eigenvalues₀ (Fin.castLE (by decide) i))
      (271437 / 12500)

private def strictOrder : Realization signature :=
  realize signature (fun _ _ x y => x < y) (fun e => nomatch e)

private theorem strictDependence : ObservationalDependence signature strictOrder := by
  intro i
  refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
  intro he
  have hbad : (1 : ℝ) < 1 := Eq.mp (congrFun he 1) zero_lt_one
  exact (lt_irrefl (1 : ℝ)) hbad

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h 1 Matrix.PosSemidef.one identity_flat

def source : Registration arena (type_of% @raw_flat_five_by_five_prefix_six_rational) where
  actual := strictOrder
  bridge := Iff.rfl
  variation := ⟨raw_flat_five_by_five_prefix_six_rational, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law strictOrder rejected rejected_law
  dependence := strictDependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@raw_flat_five_by_five_prefix_six_rational) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix.raw_flat_five_by_five_prefix_six_rational.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix.RationalRawPrefix6.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x < y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RationalRawPrefix6

end

end Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix
