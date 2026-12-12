import D5.S3.Quantum.Information.GramGeometry.RealFiveByFivePrefixBound
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFivePrefixBound
  (raw_product_bounded_five_by_five_prefix_le_305_div_16)
open LeanInformationAudit

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFivePrefixBound

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

/-- Observe the unconditional comparison while retaining the complete original law. -/
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (B : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hB : B.PosSemidef)
    (_hbound : ∀ x y : Fin 5 → ℝ, productVector x y ⬝ᵥ (B *ᵥ productVector x y) ≤
      (x ⬝ᵥ x) * (y ⬝ᵥ y)),
    let l (i : Fin 5) := hB.isHermitian.eigenvalues₀
      (Fin.castLE (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) i)
    R.readout () () (∑ i, l i) (305 / 16) ∧ (4 ≤ l 0 → (∑ i, l i) ≤ 19)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hcap : ∀ x y : Fin 5 → ℝ,
      productVector x y ⬝ᵥ ((0 : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) *ᵥ
        productVector x y) ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    intro x y
    simp only [Matrix.zero_mulVec, dotProduct_zero]
    exact mul_nonneg
      (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
      (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i))
  exact (h 0 Matrix.PosSemidef.zero hcap).1

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
  intro he
  have hbad : (1 : ℝ) ≤ 0 := Eq.mp (congrFun he 0) (le_refl 0)
  exact (by norm_num : ¬ (1 : ℝ) ≤ 0) hbad

def source : Registration arena
    (type_of% @raw_product_bounded_five_by_five_prefix_le_305_div_16) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@raw_product_bounded_five_by_five_prefix_le_305_div_16, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@raw_product_bounded_five_by_five_prefix_le_305_div_16) (Realization signature) Type Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFivePrefixBound.raw_product_bounded_five_by_five_prefix_le_305_div_16.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFivePrefixBound.source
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
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFivePrefixBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFivePrefixBound
