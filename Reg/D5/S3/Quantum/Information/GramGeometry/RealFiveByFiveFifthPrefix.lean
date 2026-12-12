import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefix
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.LinearAlgebra.Eigenspace.Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefix (raw_flat_five_by_five_prefix_five raw_flat_five_by_five_prefix_five_of_leading_tie)

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefix
noncomputable section
private abbrev J := Fin 5 × Fin 5
private abbrev Raw := Matrix J J ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

/-- The order relation is applied to the actual covariance eigenvalues
and bounds written in the source proposition. -/
private def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
  intro he
  have hbad : (1 : ℝ) ≤ 0 := Eq.mp (congrFun he 0) le_rfl
  norm_num at hbad

private theorem identity_flat (x y : Fin 5 → ℝ) :
    productVector x y ⬝ᵥ ((1 : Raw) *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  rw [Matrix.one_mulVec]
  simp only [dotProduct, productVector, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

private theorem identity_eigenvalues (i : Fin (Fintype.card J)) :
    (Matrix.PosSemidef.one (n := J) (R := ℝ)).isHermitian.eigenvalues₀ i = 1 := by
  have hx := (Matrix.PosSemidef.one (n := J) (R := ℝ)).isHermitian.roots_charpoly_eq_eigenvalues₀
  rw [Matrix.charpoly_one, Polynomial.roots_pow, ← Polynomial.C_1, Polynomial.roots_X_sub_C] at hx
  have hi : (RCLike.ofReal ((Matrix.PosSemidef.one (n := J) (R := ℝ)).isHermitian.eigenvalues₀ i) : ℝ)
      ∈ Multiset.map (RCLike.ofReal ∘
        (Matrix.PosSemidef.one (n := J) (R := ℝ)).isHermitian.eigenvalues₀) Finset.univ.val :=
    Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  rw [← hx] at hi
  simpa using hi

namespace PrefixFive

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
  Law R := ∀ (C : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hC : C.PosSemidef)
    (_hflat : ∀ x y, productVector x y ⬝ᵥ (C *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)),
    R.readout () () (∑ i : Fin 5, hC.isHermitian.eigenvalues₀ (Fin.castLE (by decide) i)) (19243 / 1000)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h 1 Matrix.PosSemidef.one identity_flat

def source : Registration arena (type_of% @raw_flat_five_by_five_prefix_five) where
  actual := strictActual
  bridge := Iff.rfl
  variation := ⟨@raw_flat_five_by_five_prefix_five, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law strictActual rejected rejected_law
  dependence := strictDependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@raw_flat_five_by_five_prefix_five) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefix.raw_flat_five_by_five_prefix_five.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefix.PrefixFive.source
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
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefix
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

#print axioms audit

end PrefixFive

namespace PrefixFiveLeadingTie
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (C : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hC : C.PosSemidef)
    (_hflat : ∀ x y, productVector x y ⬝ᵥ (C *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (_htie : hC.isHermitian.eigenvalues₀ ⟨0, by decide⟩ =
      hC.isHermitian.eigenvalues₀ ⟨1, by decide⟩),
    R.readout () () (∑ i : Fin 5, hC.isHermitian.eigenvalues₀ (Fin.castLE (by decide) i)) (95681 / 5019)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h 1 Matrix.PosSemidef.one identity_flat ((identity_eigenvalues _).trans (identity_eigenvalues _).symm)

def source : Registration arena (type_of% @raw_flat_five_by_five_prefix_five_of_leading_tie) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@raw_flat_five_by_five_prefix_five_of_leading_tie, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@raw_flat_five_by_five_prefix_five_of_leading_tie) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefix.raw_flat_five_by_five_prefix_five_of_leading_tie.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefix.PrefixFiveLeadingTie.source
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
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefix
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end PrefixFiveLeadingTie
end
end Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefix
