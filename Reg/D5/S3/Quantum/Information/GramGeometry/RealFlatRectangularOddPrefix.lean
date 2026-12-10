import D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix
  (raw_product_bounded_rectangular_prefix_odd_le raw_product_bounded_five_by_five_prefix_lt
    raw_product_bounded_five_by_five_prefix_le_583)

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix
noncomputable section

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Nat (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization sig :=
  realize sig (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {m n : ℕ} (hm : 2 ≤ m) (hodd : Odd n)
    (B : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (hB : B.PosSemidef)
    (hbound : ∀ (x : Fin m → ℝ) (y : Fin n → ℝ),
      productVector x y ⬝ᵥ (B *ᵥ productVector x y) ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y)),
    R.readout () m
      (∑ a : Fin n, hB.isHermitian.eigenvalues₀
        (Fin.castLE (show n ≤ Fintype.card (Fin m × Fin n) by
          simpa only [Fintype.card_prod, Fintype.card_fin, one_mul] using
            (Nat.mul_le_mul_right n (show 1 ≤ m by omega))) a))
      (((n : ℝ) - 1) * (m : ℝ) + 1)

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨2, (0 : ℝ), (1 : ℝ), ?_⟩
  intro he
  have hbad : (1 : ℝ) ≤ 0 := Eq.mp (congrFun he 0) le_rfl
  norm_num at hbad

private theorem identity_flat {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) :
    let B : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ := 1
    productVector x y ⬝ᵥ (B *ᵥ productVector x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  dsimp only
  rw [Matrix.one_mulVec]
  simp only [dotProduct, productVector, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h (m := 2) (n := 5) (by decide) (by decide) 1 Matrix.PosSemidef.one
    (fun x y => (identity_flat x y).le)

def source : Registration arena (type_of% @raw_product_bounded_rectangular_prefix_odd_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@raw_product_bounded_rectangular_prefix_odd_le, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@raw_product_bounded_rectangular_prefix_odd_le) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix.raw_product_bounded_rectangular_prefix_odd_le.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix.source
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
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace StrictFive

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)


private def strictActual : Realization signature :=
  realize signature (fun _ _ x y => x < y) (fun e => nomatch e)

private theorem strictDependence : ObservationalDependence signature strictActual := by
  intro i
  refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
  intro he
  have himpossible : (1 : ℝ) < 1 := Eq.mp (congrFun he 1) (by norm_num : (0 : ℝ) < 1)
  exact (lt_irrefl 1) himpossible

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (B : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hB : B.PosSemidef)
    (_hbound : ∀ (x : Fin 5 → ℝ) (y : Fin 5 → ℝ),
      productVector x y ⬝ᵥ (B *ᵥ productVector x y) ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y)),
    R.readout () () (∑ i : Fin 5, hB.isHermitian.eigenvalues₀
      (Fin.castLE (by decide) i)) 21

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h 1 Matrix.PosSemidef.one (fun x y => (identity_flat x y).le)

def source : Registration arena (type_of% @raw_product_bounded_five_by_five_prefix_lt) where
  actual := strictActual
  bridge := Iff.rfl
  variation := ⟨@raw_product_bounded_five_by_five_prefix_lt, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law strictActual rejected rejected_law
  dependence := strictDependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@raw_product_bounded_five_by_five_prefix_lt) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix.raw_product_bounded_five_by_five_prefix_lt.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix.StrictFive.source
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
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix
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

end StrictFive

namespace PolarFive

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)


private def actualReadout : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private theorem readoutDependence : ObservationalDependence signature actualReadout := by
  intro i
  refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
  intro he
  have himpossible : (1 : ℝ) ≤ 0 := Eq.mp (congrFun he 0) (le_refl 0)
  exact (by norm_num : ¬ (1 : ℝ) ≤ 0) himpossible

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (B : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hB : B.PosSemidef)
    (_hbound : ∀ (x : Fin 5 → ℝ) (y : Fin 5 → ℝ),
      productVector x y ⬝ᵥ (B *ᵥ productVector x y) ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y)),
    R.readout () () (∑ i : Fin 5, hB.isHermitian.eigenvalues₀
      (Fin.castLE (by decide) i)) (58 / 3)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h 1 Matrix.PosSemidef.one (fun x y => (identity_flat x y).le)

def source : Registration arena (type_of% @raw_product_bounded_five_by_five_prefix_le_583) where
  actual := actualReadout
  bridge := Iff.rfl
  variation := ⟨@raw_product_bounded_five_by_five_prefix_le_583, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actualReadout rejected rejected_law
  dependence := readoutDependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@raw_product_bounded_five_by_five_prefix_le_583) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix.raw_product_bounded_five_by_five_prefix_le_583.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix.PolarFive.source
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
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix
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

end PolarFive

end
end Reg.D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix
