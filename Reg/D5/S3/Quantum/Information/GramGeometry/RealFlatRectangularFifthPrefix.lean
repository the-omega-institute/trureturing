import D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularFifthPrefix
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularFifthPrefix (raw_flat_rectangular_prefix_five_le)

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularFifthPrefix
noncomputable section

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Nat (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization sig :=
  realize sig (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {m : ℕ} (hm : 2 ≤ m)
    (B : Matrix (Fin m × Fin 5) (Fin m × Fin 5) ℝ) (hB : B.PosSemidef)
    (hflat : ∀ (x : Fin m → ℝ) (y : Fin 5 → ℝ),
      productVector x y ⬝ᵥ (B *ᵥ productVector x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y)),
    R.readout () m
      (∑ a : Fin 5, hB.isHermitian.eigenvalues₀
        (Fin.castLE (show 5 ≤ Fintype.card (Fin m × Fin 5) by
          simp only [Fintype.card_prod, Fintype.card_fin]
          omega) a))
      (4 * (m : ℝ) + 1)

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨2, (0 : ℝ), (1 : ℝ), ?_⟩
  intro he
  have hbad : (1 : ℝ) ≤ 0 := Eq.mp (congrFun he 0) le_rfl
  norm_num at hbad

private theorem identity_flat (x : Fin 2 → ℝ) (y : Fin 5 → ℝ) :
    let B : Matrix (Fin 2 × Fin 5) (Fin 2 × Fin 5) ℝ := 1
    productVector x y ⬝ᵥ (B *ᵥ productVector x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  dsimp only
  rw [Matrix.one_mulVec]
  simp only [dotProduct, productVector, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h (m := 2) (by decide) 1 Matrix.PosSemidef.one identity_flat

def source : Registration arena (type_of% @raw_flat_rectangular_prefix_five_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@raw_flat_rectangular_prefix_five_le, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@raw_flat_rectangular_prefix_five_le) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularFifthPrefix.raw_flat_rectangular_prefix_five_le.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularFifthPrefix.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularFifthPrefix
    definition := none
    coordinates := #[0]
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
end Reg.D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularFifthPrefix
