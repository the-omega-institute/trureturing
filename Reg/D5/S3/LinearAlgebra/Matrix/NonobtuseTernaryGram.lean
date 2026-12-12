import D5.S3.LinearAlgebra.Matrix.NonobtuseTernaryGram
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum

open scoped Matrix BigOperators

/-! Source-bound observations of the sharp determinant comparison. -/

namespace Reg.D5.S3.LinearAlgebra.Matrix.NonobtuseTernaryGram

open _root_.D5.S3.LinearAlgebra.Matrix.NonobtuseTernaryGram
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit Matrix

set_option autoImplicit false
noncomputable section

abbrev signature : Signature :=
  SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

def ordered : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

def strict : Realization signature :=
  realize signature (fun _ _ x y => x < y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private def witness : Matrix (Fin 3) (Fin 3) ℝ :=
  (1/2 : ℝ) • 1 + (1/2 : ℝ) • _root_.Matrix.vecMulVec (fun _ => 1) (fun _ => 1)

private def testVector : Fin 3 → ℝ := ![1, -1, 0]

private theorem witness_pd : witness.PosDef := by
  have hI : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef := Matrix.PosDef.one
  have hJ : (_root_.Matrix.vecMulVec (fun _ : Fin 3 => (1 : ℝ)) (fun _ => 1)).PosSemidef := by
    simpa using _root_.Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin 3 => (1 : ℝ))
  exact (hI.smul (by norm_num : (0 : ℝ) < 1/2)).add_posSemidef
    (hJ.smul (by norm_num : (0 : ℝ) ≤ 1/2))

private theorem witness_diagonal (i : Fin 3) : witness i i = 1 := by
  norm_num [witness, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]

private theorem witness_positive (i j : Fin 3) (h : i ≠ j) : 0 < witness i j := by
  norm_num [witness, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Matrix.one_apply, h]

private theorem testVector_nonzero : testVector ≠ 0 := by
  intro h
  have he := congrFun h 0
  norm_num [testVector] at he

private theorem test_cap : testVector ⬝ᵥ (witness *ᵥ testVector) ≤
    (1/2 : ℝ) * (testVector ⬝ᵥ testVector) := by
  norm_num [witness, testVector, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply]

private theorem ordered_dependence : ObservationalDependence signature ordered := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro he
  have hh : (1 : ℝ) ≤ 0 := Eq.mp (congrFun he 0) le_rfl
  norm_num at hh

private theorem strict_dependence : ObservationalDependence signature strict := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro he
  have hh : (1 : ℝ) < 1 := Eq.mp (congrFun he 1) zero_lt_one
  exact lt_irrefl _ hh

namespace Nonobtuse

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {G : Matrix (Fin 3) (Fin 3) ℝ} (_hG : G.PosSemidef)
    (_hdiag : ∀ i, G i i = 1) (_hoff : ∀ i j, i ≠ j → 0 ≤ G i j)
    {E : ℝ} (_hE : E ≤ 1) {v : Fin 3 → ℝ} (_hv : v ≠ 0)
    (_hcap : v ⬝ᵥ (G *ᵥ v) ≤ E * (v ⬝ᵥ v)),
    R.readout () () G.det (E * (2 - E))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h (G := witness) witness_pd.posSemidef witness_diagonal (fun i j h => (witness_positive i j h).le)
    (E := 1/2) (by norm_num) (v := testVector) testVector_nonzero test_cap

def evidence : Registration arena (type_of% (@det_le_of_rayleigh)) where
  actual := ordered
  bridge := Iff.rfl
  variation := ⟨@det_le_of_rayleigh, rejected, rejected_law⟩
  sensitivity :=
    SingleDependentReadout.sensitivity arena.Law ordered rejected rejected_law
  dependence := ordered_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@det_le_of_rayleigh) (Realization signature) Unit Unit where
  unitName := `D5.S3.LinearAlgebra.Matrix.NonobtuseTernaryGram.det_le_of_rayleigh.audit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.NonobtuseTernaryGram.Nonobtuse.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.NonobtuseTernaryGram
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Nonobtuse

namespace Acute

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {G : Matrix (Fin 3) (Fin 3) ℝ} (_hG : G.PosDef)
    (_hdiag : ∀ i, G i i = 1) (_hoff : ∀ i j, i ≠ j → 0 < G i j)
    {E : ℝ} (_hE : E ≤ 1) {v : Fin 3 → ℝ} (_hv : v ≠ 0)
    (_hcap : v ⬝ᵥ (G *ᵥ v) ≤ E * (v ⬝ᵥ v)),
    R.readout () () G.det (E * (2 - E))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h (G := witness) witness_pd witness_diagonal witness_positive
    (E := 1/2) (by norm_num) (v := testVector) testVector_nonzero test_cap

def evidence : Registration arena (type_of% (@det_lt_of_rayleigh)) where
  actual := strict
  bridge := Iff.rfl
  variation := ⟨@det_lt_of_rayleigh, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law strict rejected rejected_law
  dependence := strict_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@det_lt_of_rayleigh) (Realization signature) Unit Unit where
  unitName := `D5.S3.LinearAlgebra.Matrix.NonobtuseTernaryGram.det_lt_of_rayleigh.audit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.NonobtuseTernaryGram.Acute.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x < y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.NonobtuseTernaryGram
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Acute

end
end Reg.D5.S3.LinearAlgebra.Matrix.NonobtuseTernaryGram
