import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveMiddleFifthBound
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-!
# Registration of the strict fifth-eigenvalue bound

The readout compares the fifth ordered value with the strict ceiling. A padded
quaternion multiplication factor satisfies every premise and separates the
actual readout from an intervention that fixes the comparison ceiling at zero.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open LeanInformationAudit
open scoped BigOperators
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal
  (gramSlice slice_pairing)
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveMiddleFifthBound
  (fifth_lt_of_leading_factor)

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveMiddleFifthBound

noncomputable section

private abbrev Factor := Matrix (Fin 5) (Fin 5 × Fin 5) ℝ
private abbrev E₅ := EuclideanSpace ℝ (Fin 5)

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x < y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ x _ => x < 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (G : Factor) (l : Fin 5 → ℝ)
    (_hl : Antitone l) (_hG : G * Gᵀ = diagonal l)
    (_hcap : ∀ z : E₅, ‖z‖ = 1 → ∀ x y : Fin 5 → ℝ,
      (x ⬝ᵥ (gramSlice G z *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (_htop : l 0 ≤ 4) (_hbudget : (4 - l 1) + (4 - l 2) + (4 - l 3) ≤ 3 / 16),
    R.readout () () (l 4) ((88013 : ℝ) / 30000)

private def quaternionSlices : Fin 5 → Matrix (Fin 5) (Fin 5) ℝ := ![
  !![1,  0,  0,  0, 0;
     0, -1,  0,  0, 0;
     0,  0, -1,  0, 0;
     0,  0,  0, -1, 0;
     0,  0,  0,  0, 0],
  !![0,  1,  0,  0, 0;
     1,  0,  0,  0, 0;
     0,  0,  0,  1, 0;
     0,  0, -1,  0, 0;
     0,  0,  0,  0, 0],
  !![0,  0,  1,  0, 0;
     0,  0,  0, -1, 0;
     1,  0,  0,  0, 0;
     0,  1,  0,  0, 0;
     0,  0,  0,  0, 0],
  !![0,  0,  0,  1, 0;
     0,  0,  1,  0, 0;
     0, -1,  0,  0, 0;
     1,  0,  0,  0, 0;
     0,  0,  0,  0, 0],
  0]

private def witnessFactor : Factor := fun k ij => quaternionSlices k ij.1 ij.2

private def witnessSpectrum (i : Fin 5) : ℝ := if i < 4 then 4 else 0

private theorem witness_antitone : Antitone witnessSpectrum := by
  intro i j hij
  by_cases hj : j < 4
  · have hi := hij.trans_lt hj
    simp [witnessSpectrum, hi, hj]
  · simp only [witnessSpectrum, ite_eq_right hj]
    split <;> norm_num

private theorem witness_gram :
    witnessFactor * witnessFactorᵀ = diagonal witnessSpectrum := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [witnessFactor, quaternionSlices, witnessSpectrum, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_five]

private theorem witness_product_sq (x y : Fin 5 → ℝ) :
    (∑ k, (witnessFactor *ᵥ productVector x y) k ^ 2) =
      (∑ i : Fin 4, x i.castSucc ^ 2) * (∑ j : Fin 4, y j.castSucc ^ 2) := by
  simp [mulVec, dotProduct, witnessFactor, quaternionSlices, productVector,
    Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_four]
  ring

private theorem witness_cap (z : E₅) (hz : ‖z‖ = 1) (x y : Fin 5 → ℝ) :
    (x ⬝ᵥ (gramSlice witnessFactor z *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  rw [slice_pairing]
  let v : E₅ := WithLp.toLp 2 (witnessFactor *ᵥ productVector x y)
  have h := abs_real_inner_le_norm z v
  rw [hz, one_mul] at h
  have hsq : (inner ℝ z v) ^ 2 ≤ ‖v‖ ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 h
  apply hsq.trans
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ k, (witnessFactor *ᵥ productVector x y) k ^ 2) ≤ _
  rw [witness_product_sq]
  calc
    _ ≤ ((∑ i : Fin 4, x i.castSucc ^ 2) + x (Fin.last 4) ^ 2) *
        ((∑ j : Fin 4, y j.castSucc ^ 2) + y (Fin.last 4) ^ 2) :=
      mul_le_mul (le_add_of_nonneg_right (sq_nonneg _))
        (le_add_of_nonneg_right (sq_nonneg _))
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        (add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _))
    _ = _ := by simp only [dotProduct, ← pow_two, Fin.sum_univ_castSucc]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have htop : witnessSpectrum 0 ≤ 4 := by norm_num [witnessSpectrum]
  have hbudget : (4 - witnessSpectrum 1) + (4 - witnessSpectrum 2) +
      (4 - witnessSpectrum 3) ≤ 3 / 16 := by
    norm_num [witnessSpectrum]
  have hbad : witnessSpectrum 4 < 0 :=
    h witnessFactor witnessSpectrum witness_antitone witness_gram witness_cap htop hbudget
  norm_num [witnessSpectrum] at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
  intro he
  have hbad : (1 : ℝ) < 1 := Eq.mp (congrFun he 1) (by norm_num : (0 : ℝ) < 1)
  exact (lt_irrefl 1) hbad

def source : Registration arena (type_of% @fifth_lt_of_leading_factor) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fifth_lt_of_leading_factor, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fifth_lt_of_leading_factor) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveMiddleFifthBound.fifth_lt_of_leading_factor.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveMiddleFifthBound.source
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
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveMiddleFifthBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveMiddleFifthBound
