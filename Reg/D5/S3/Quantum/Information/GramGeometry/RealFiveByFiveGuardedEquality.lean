import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveGuardedEquality
import D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-!
# Registration of guarded fifth-prefix equality

The readout tests equality of the leading-five sum to nineteen. An attained
flat-product purity maximizer witnesses the guard and all five stated eigenvalues.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators Matrix
open LeanInformationAudit
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
  (raw_spectrum_of_maximal_flat_purity sharp_normalized_flat_five_by_five_purity)
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveGuardedEquality
  (raw_product_bounded_five_by_five_prefix_eq_nineteen_iff_of_top_ge_four)

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveGuardedEquality

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (B : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hB : B.PosSemidef)
    (_hbound : ∀ x y : Fin 5 → ℝ, productVector x y ⬝ᵥ (B *ᵥ productVector x y) ≤
      (x ⬝ᵥ x) * (y ⬝ᵥ y)),
    let l (i : Fin 5) := hB.isHermitian.eigenvalues₀
      (Fin.castLE (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) i)
    4 ≤ l 0 → (R.readout () () (∑ i, l i) 19 ↔
      l 0 = 5 ∧ l 1 = 4 ∧ l 2 = 4 ∧ l 3 = 4 ∧ l 4 = 2)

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
  let l (i : Fin 5) := (hB.smul h25).isHermitian.eigenvalues₀
    (Fin.castLE (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) i)
  have hl (i : Fin 5) : l i = (([5, 4, 4, 4, 2, 2, 2, 2] : List ℝ)[(i : ℕ)]?).getD 0 :=
    raw_spectrum_of_maximal_flat_purity B hB hflat he (Fin.castLE (by decide) i)
  have htop : l 0 = 5 := by simpa using hl 0
  have hguard : 4 ≤ l 0 := by rw [htop]; norm_num
  exact (h _ (hB.smul h25) hcap hguard).mpr
    ⟨htop, by simpa using hl 1, by simpa using hl 2, by simpa using hl 3,
      by simpa using hl 4⟩

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
  intro he
  exact zero_ne_one (Eq.mp (congrFun he 0) rfl).symm

def source : Registration arena
    (type_of% @raw_product_bounded_five_by_five_prefix_eq_nineteen_iff_of_top_ge_four) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@raw_product_bounded_five_by_five_prefix_eq_nineteen_iff_of_top_ge_four,
      rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@raw_product_bounded_five_by_five_prefix_eq_nineteen_iff_of_top_ge_four)
    (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveGuardedEquality.raw_product_bounded_five_by_five_prefix_eq_nineteen_iff_of_top_ge_four.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveGuardedEquality.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveGuardedEquality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveGuardedEquality
