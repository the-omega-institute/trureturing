import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefixCrossBlock
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
set_option maxHeartbeats 600000
open Matrix
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefixCrossBlock (splitProduct flat_psd_prefix_five_le_nineteen_of_coupling)
namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefixCrossBlock.Coupling
noncomputable section
private abbrev L := Fin 2 × Fin 5
private abbrev R := Fin 3 × Fin 5
private abbrev J := L ⊕ R
private abbrev Raw := Matrix J J ℝ
private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)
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
private theorem prod_dot {I K : Type} [Fintype I] [Fintype K] (x : I → ℝ) (y : K → ℝ) :
    productVector x y ⬝ᵥ productVector x y = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simp only [dotProduct, productVector, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)
private theorem identity_flat (x : Fin 2 ⊕ Fin 3 → ℝ) (y : Fin 5 → ℝ) :
    splitProduct x y ⬝ᵥ ((1 : Raw) *ᵥ splitProduct x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  rw [Matrix.one_mulVec, Matrix.dotProduct_block (splitProduct x y), Matrix.dotProduct_block x x]
  change (productVector (x ∘ Sum.inl) y ⬝ᵥ productVector (x ∘ Sum.inl) y) +
    (productVector (x ∘ Sum.inr) y ⬝ᵥ productVector (x ∘ Sum.inr) y) =
    (((x ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inl)) + ((x ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inr))) * (y ⬝ᵥ y)
  rw [prod_dot, prod_dot, add_mul]
private theorem identity_budget :
    let X := (1 : Raw).submatrix Sum.inl Sum.inr
    (∑ i : Fin 5, Xᵀ.toEuclideanLin.singularValues i.val ^ 2) ≤ 36/5 := by
  have hX : (1 : Raw).submatrix Sum.inl Sum.inr = (0 : Matrix L R ℝ) := by
    ext i j
    simp [Matrix.submatrix]
  dsimp only
  rw [hX]
  norm_num [LinearMap.singularValues_zero]
private abbrev arena : Arena where
  signature := signature
  Law A := ∀ (C : Raw) (hC : C.PosSemidef)
    (_hflat : ∀ x y, splitProduct x y ⬝ᵥ (C *ᵥ splitProduct x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (_hbudget : let X := C.submatrix Sum.inl Sum.inr
      (∑ i : Fin 5, Xᵀ.toEuclideanLin.singularValues i.val ^ 2) ≤ 36/5),
    A.readout () () (∑ i : Fin 5, hC.isHermitian.eigenvalues₀ (Fin.castLE (by decide) i)) 19
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h 1 Matrix.PosSemidef.one identity_flat identity_budget

def source : Registration arena (type_of% @flat_psd_prefix_five_le_nineteen_of_coupling) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@flat_psd_prefix_five_le_nineteen_of_coupling, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@flat_psd_prefix_five_le_nineteen_of_coupling) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefixCrossBlock.flat_psd_prefix_five_le_nineteen_of_coupling.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefixCrossBlock.Coupling.source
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
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefixCrossBlock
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

end

end Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefixCrossBlock.Coupling
