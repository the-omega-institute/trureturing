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

namespace ContractingPlane
open scoped RealInnerProductSpace
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal (rectangularGramSlice)
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix.Internal (le_of_contracting_slice_plane)
universe u

private abbrev planeArena : Arena where
  signature := sig
  Law R := ∀ {κ : Type u} [Fintype κ] {n : ℕ} (_hodd : Odd n)
    (G : Matrix κ (Fin n × Fin n) ℝ)
    (_hcontract : ∀ (x : EuclideanSpace ℝ κ), ‖x‖ = 1 →
      ((1 : Matrix (Fin n) (Fin n) ℝ) -
        (rectangularGramSlice G x)ᵀ * rectangularGramSlice G x).PosSemidef)
    (w : Fin 2 → EuclideanSpace ℝ κ) (_hw : Orthonormal ℝ w)
    (l : Fin 2 → ℝ) (_heig : ∀ i, (G * Gᵀ) *ᵥ (w i).ofLp = l i • (w i).ofLp)
    (q : ℝ) (_hl : ∀ i, q ≤ l i), R.readout () n q ((n : ℝ) - 1)

private def strict : Realization sig :=
  realize sig (fun _ _ x y => x < y) (fun e => nomatch e)

private theorem rejects : ¬ planeArena.{u}.Law strict := by
  intro h
  let w (i : Fin 2) := EuclideanSpace.basisFun (ULift.{u} (Fin 2)) ℝ (ULift.up i)
  have hw : Orthonormal ℝ w :=
    (EuclideanSpace.basisFun (ULift.{u} (Fin 2)) ℝ).orthonormal.comp _ ULift.up_injective
  let G : Matrix (ULift.{u} (Fin 2)) (Fin 1 × Fin 1) ℝ := 0
  have hcontract (x : EuclideanSpace ℝ (ULift.{u} (Fin 2))) (_hx : ‖x‖ = 1) :
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) -
        (rectangularGramSlice G x)ᵀ * rectangularGramSlice G x).PosSemidef := by
    have hz : rectangularGramSlice G x = 0 := by
      ext i j
      change (∑ k : ULift.{u} (Fin 2), x k * (0 : ℝ)) = 0
      simp
    simpa [hz] using (Matrix.PosSemidef.one (n := Fin 1) (R := ℝ))
  have impossible := h (n := 1) (by decide) G hcontract w hw 0 (by simp [G]) 0
    (fun i => by change (0 : ℝ) ≤ 0; exact le_rfl)
  simp [strict, realize] at impossible

def source : Registration planeArena (type_of% @le_of_contracting_slice_plane.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@le_of_contracting_slice_plane.{u}, strict, rejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    planeArena.Law actual strict rejects
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@le_of_contracting_slice_plane.{u}) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix.Internal.le_of_contracting_slice_plane.audit
  realizationName :=
    `Reg.D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix.ContractingPlane.source
  realizationSource := none
  generated := false
  arena := .source ⟨planeArena⟩
  objectArena := .source ⟨planeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source planeArena ⟨source.{u}⟩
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
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ContractingPlane

namespace RectangularFactors
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal
  (rectangularGramSlice)
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix.Internal
  (exists_rectangular_prefix_factors)

private def lowerCap : Realization sig :=
  realize sig (fun _ _ x y => x + 3 ≤ y) (fun e => nomatch e)

private abbrev factorArena : Arena where
  signature := sig
  Law R := ∀ {m n : ℕ} (hn : n ≤ Fintype.card (Fin m × Fin n))
    (B : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (hB : B.PosSemidef)
    (_hbound : ∀ (x : Fin m → ℝ) (y : Fin n → ℝ),
      productVector x y ⬝ᵥ (B *ᵥ productVector x y) ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y)),
    ∃ (T : Matrix (Fin m) (Fin n × Fin n) ℝ) (G : Matrix (Fin n) (Fin m × Fin n) ℝ),
      (∀ (w : EuclideanSpace ℝ (Fin m)), ‖w‖ = 1 →
        ((1 : Matrix (Fin n) (Fin n) ℝ) -
          (rectangularGramSlice T w)ᵀ * rectangularGramSlice T w).PosSemidef) ∧
      (T * Tᵀ).trace = (G * Gᵀ).trace ∧
      G * Gᵀ = Matrix.diagonal (fun a => hB.isHermitian.eigenvalues₀
        (Fin.castLE hn a)) ∧
      (∀ x y, R.readout () m ((G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y))
        ((x ⬝ᵥ x) * (y ⬝ᵥ y)))

private theorem rejects : ¬ factorArena.Law lowerCap := by
  intro h
  obtain ⟨_, G, _, _, _, hcap⟩ := h (m := 2) (n := 1) (by decide) 1 Matrix.PosSemidef.one
    (fun x y => (identity_flat x y).le)
  let z := G *ᵥ productVector (1 : Fin 2 → ℝ) (1 : Fin 1 → ℝ)
  have hbad := hcap (1 : Fin 2 → ℝ) (1 : Fin 1 → ℝ)
  change z ⬝ᵥ z + 3 ≤ ((1 : Fin 2 → ℝ) ⬝ᵥ 1) * ((1 : Fin 1 → ℝ) ⬝ᵥ 1) at hbad
  norm_num [dotProduct, Fin.sum_univ_two] at hbad
  linarith only [hbad, mul_self_nonneg (z 0)]

def source : Registration factorArena (type_of% @exists_rectangular_prefix_factors) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_rectangular_prefix_factors, lowerCap, rejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    factorArena.Law actual lowerCap rejects
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_rectangular_prefix_factors) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix.Internal.exists_rectangular_prefix_factors.audit
  realizationName :=
    `Reg.D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix.RectangularFactors.source
  realizationSource := none
  generated := false
  arena := .source ⟨factorArena⟩
  objectArena := .source ⟨factorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source factorArena ⟨source⟩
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
      path := #["body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "body", "arg", "arg", "arg", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RectangularFactors

open scoped RealInnerProductSpace
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal
  (rectangularGramSlice)
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix.Internal
  (slice_trace norm_sq_of_orthonormal_sum)

private abbrev scalarEqualitySignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private abbrev EqR : ℝ → ℝ → Prop := Eq

private def strictScalar : Realization scalarEqualitySignature :=
  realize scalarEqualitySignature (fun _ _ x y => x < y) (fun e => nomatch e)

private theorem scalarEqualityDependence :
    ObservationalDependence scalarEqualitySignature
      (realize scalarEqualitySignature (fun _ _ => EqR) (fun e => nomatch e)) := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mp (congrFun h 0) rfl).symm

namespace SliceTrace
universe u

private abbrev arena : Arena where
  signature := scalarEqualitySignature
  Law R := ∀ {n : ℕ} {κ : Type u} [Fintype κ]
    (G : Matrix κ (Fin n × Fin n) ℝ) (w : EuclideanSpace ℝ κ),
    R.readout () () ((rectangularGramSlice G w)ᵀ * rectangularGramSlice G w).trace
      (w.ofLp ⬝ᵥ ((G * Gᵀ) *ᵥ w.ofLp))

private theorem rejects : ¬ arena.{u}.Law strictScalar := by
  intro h
  let G : Matrix (ULift.{u} (Fin 1)) (Fin 1 × Fin 1) ℝ := 0
  let w : EuclideanSpace ℝ (ULift.{u} (Fin 1)) := 0
  have bad := h G w
  change ((rectangularGramSlice G w)ᵀ * rectangularGramSlice G w).trace < _ at bad
  rw [slice_trace] at bad
  exact (lt_irrefl _) bad

def source : Registration arena (type_of% @slice_trace.{u}) where
  actual := (realize scalarEqualitySignature (fun _ _ => EqR) (fun e => nomatch e))
  bridge := Iff.rfl
  variation := ⟨@slice_trace.{u}, strictScalar, rejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law (realize scalarEqualitySignature (fun _ _ => EqR) (fun e => nomatch e)) strictScalar rejects
  dependence := scalarEqualityDependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@slice_trace.{u}) (Realization scalarEqualitySignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix.Internal.slice_trace.audit
  realizationName :=
    `Reg.D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix.SliceTrace.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarEqualitySignature (fun _ _ => EqR) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix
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

end SliceTrace

namespace OrthonormalSumNorm
universe u

private abbrev arena : Arena where
  signature := scalarEqualitySignature
  Law R := ∀ {ι : Type u} [Fintype ι] (w : ι → EuclideanSpace ℝ (Fin 5))
    (_hw : Orthonormal ℝ w) (r : ι → ℝ),
    R.readout () () (‖∑ i, r i • w i‖ ^ 2) (r ⬝ᵥ r)

private theorem rejects : ¬ arena.{u}.Law strictScalar := by
  intro h
  let w (i : ULift.{u} (Fin 5)) := EuclideanSpace.basisFun (Fin 5) ℝ i.down
  have hw : Orthonormal ℝ w :=
    (EuclideanSpace.basisFun (Fin 5) ℝ).orthonormal.comp _ ULift.down_injective
  let r : ULift.{u} (Fin 5) → ℝ := 0
  have bad := h w hw r
  change ‖∑ i, r i • w i‖ ^ 2 < _ at bad
  rw [norm_sq_of_orthonormal_sum w hw] at bad
  exact (lt_irrefl _) bad

def source : Registration arena (type_of% @norm_sq_of_orthonormal_sum.{u}) where
  actual := (realize scalarEqualitySignature (fun _ _ => EqR) (fun e => nomatch e))
  bridge := Iff.rfl
  variation := ⟨@norm_sq_of_orthonormal_sum.{u}, strictScalar, rejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law (realize scalarEqualitySignature (fun _ _ => EqR) (fun e => nomatch e)) strictScalar rejects
  dependence := scalarEqualityDependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@norm_sq_of_orthonormal_sum.{u}) (Realization scalarEqualitySignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix.Internal.norm_sq_of_orthonormal_sum.audit
  realizationName :=
    `Reg.D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix.OrthonormalSumNorm.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarEqualitySignature (fun _ _ => EqR) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix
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

end OrthonormalSumNorm

end
end Reg.D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix
