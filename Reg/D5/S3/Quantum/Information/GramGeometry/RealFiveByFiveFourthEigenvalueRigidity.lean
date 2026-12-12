import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFourthEigenvalueRigidity
import D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-!
# Registration of fourth-eigenvalue rigidity

The readout varies the comparison with the fifth eigenvalue. An attained flat-product
purity maximizer supplies a raw Gram that satisfies the fourth-eigenvalue guard.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open LeanInformationAudit
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
  (raw_spectrum_of_maximal_flat_purity sharp_normalized_flat_five_by_five_purity)
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFourthEigenvalueRigidity
  (raw_product_bounded_five_by_five_fifth_eigenvalue_le_two_of_fourth_ge_four)

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFourthEigenvalueRigidity

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (B : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hB : B.PosSemidef)
    (_hbound : ∀ x y : Fin 5 → ℝ, productVector x y ⬝ᵥ (B *ᵥ productVector x y) ≤
      (x ⬝ᵥ x) * (y ⬝ᵥ y)),
    let l (i : Fin 5) := hB.isHermitian.eigenvalues₀
      (Fin.castLE (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) i)
    4 ≤ l 3 → R.readout () () (l 4) 2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨B, hB, _, hflat, he⟩ := sharp_normalized_flat_five_by_five_purity.1
  have h25 : (0 : ℝ) ≤ 25 := by norm_num
  have hcap (x y : Fin 5 → ℝ) :
      productVector x y ⬝ᵥ (((25 : ℝ) • B) *ᵥ productVector x y) ≤
        (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hflat]
    ring_nf
    exact le_rfl
  have hfour :
      4 ≤ (hB.smul h25).isHermitian.eigenvalues₀
        (Fin.castLE (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) (3 : Fin 5)) := by
    have hs := raw_spectrum_of_maximal_flat_purity B hB hflat he 3
    norm_num at hs
    exact hs.ge
  exact h _ (hB.smul h25) hcap hfour

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
  intro he
  have hbad : (1 : ℝ) ≤ 0 := Eq.mp (congrFun he 0) (le_refl 0)
  exact (by norm_num : ¬ (1 : ℝ) ≤ 0) hbad

def source : Registration arena
    (type_of% @raw_product_bounded_five_by_five_fifth_eigenvalue_le_two_of_fourth_ge_four) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@raw_product_bounded_five_by_five_fifth_eigenvalue_le_two_of_fourth_ge_four,
      rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@raw_product_bounded_five_by_five_fifth_eigenvalue_le_two_of_fourth_ge_four)
    (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFourthEigenvalueRigidity.raw_product_bounded_five_by_five_fifth_eigenvalue_le_two_of_fourth_ge_four.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFourthEigenvalueRigidity.source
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
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFourthEigenvalueRigidity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFourthEigenvalueRigidity
