import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.LineAllEvenTenPoint.CoordinateExclusion
import Reg.Support.SingleDependentReadout
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Source-bound observation of quotient parity on finite sets in real three-space. -/

open LeanInformationAudit LineAllEven42059
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.LineAllEvenTenPoint

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Geometry.LineAllEvenTenPoint.CoordinateExclusion

abbrev V := Fin 3 → ℝ

private def point (i : Fin 10) : V :=
  if i.val < 8 then Pi.single 0 (i.val : ℝ)
  else if i.val = 8 then Pi.single 1 1 else Pi.single 2 1

private theorem point_readout (i : Fin 10) :
    point i 0 + 8 * point i 1 + 9 * point i 2 = (i.val : ℝ) := by
  fin_cases i <;> norm_num [point, Pi.single_apply]

private theorem point_injective : Function.Injective point := by
  intro i j h
  have hreadout := congrArg (fun p : V => p 0 + 8 * p 1 + 9 * p 2) h
  change point i 0 + 8 * point i 1 + 9 * point i 2 =
    point j 0 + 8 * point j 1 + 9 * point j 2 at hreadout
  rw [point_readout, point_readout] at hreadout
  exact Fin.ext (Nat.cast_injective hreadout)

private def tenPoints : Finset V := Finset.univ.image point

private theorem tenPoints_card : tenPoints.card = 10 := by
  simp [tenPoints, Finset.card_image_of_injective _ point_injective]

private theorem point_mem_tenPoints (i : Fin 10) : point i ∈ tenPoints :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

private theorem tenPoints_span : affineSpan ℝ (tenPoints : Set V) = ⊤ := by
  let A := affineSpan ℝ (tenPoints : Set V)
  have inA (i : Fin 10) : point i ∈ A :=
    subset_affineSpan ℝ _ (point_mem_tenPoints i)
  have hzero : point 0 = 0 := by
    ext j
    fin_cases j <;> norm_num [point, Pi.single_apply]
  have unit_mem (j : Fin 3) : Pi.single j (1 : ℝ) ∈ A.direction := by
    have h (i : Fin 10) : point i ∈ A.direction := by
      simpa [hzero] using AffineSubspace.vsub_mem_direction (inA i) (inA 0)
    fin_cases j
    · simpa [point] using h 1
    · simpa [point] using h 8
    · simpa [point] using h 9
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨point 0, inA 0⟩).mp
  apply (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun ℝ (Fin 3))).mpr
  intro j
  simpa only [Pi.basisFun_apply] using unit_mem j

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Finset V) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ _ S => @decide (LineAllEven S) (Classical.propDecidable _))
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => true) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {S : Finset V}, S.card = 10 →
    affineSpan ℝ (S : Set V) = ⊤ → ¬ (R.readout () () S = true)

private theorem rejected_not_law : ¬ arena.Law rejected := by
  intro h
  exact h tenPoints_card tenPoints_span rfl

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  classical
  refine ⟨(), ∅, {0}, ?_⟩
  have hempty : LineAllEven (∅ : Finset V) := by
    intro d hd
    simp
  have hsingle : ¬ LineAllEven ({0} : Finset V) := by
    intro h
    have hd : Pi.single (0 : Fin 3) (1 : ℝ) ≠ (0 : V) := by
      intro hz
      simpa using congrFun hz 0
    have h := h _ hd
    simp at h
  simp [actual, realize, hempty, hsingle]

private theorem actual_law : arena.Law actual := by
  intro S hCard hSpan h
  exact no_spanning_tenPoint_lineAllEven_fin3 hCard hSpan
    (@of_decide_eq_true (LineAllEven S) (Classical.propDecidable _) h)

def family : Registration arena (type_of% (@no_spanning_tenPoint_lineAllEven_fin3)) where
  actual := actual
  bridge := by simp [arena, actual, realize, decide_eq_true_eq]
  variation := ⟨actual_law, rejected, rejected_not_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_not_law
  dependence := actual_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@no_spanning_tenPoint_lineAllEven_fin3) (Realization signature) Type Unit := {
  unitName :=
    `D5.S3.Geometry.LineAllEvenTenPoint.no_spanning_tenPoint_lineAllEven_fin3.__information_unit
  realizationName := `Reg.D5.S3.Geometry.LineAllEvenTenPoint.CoordinateExclusion.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ S => @decide (LineAllEven S) (Classical.propDecidable _))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.LineAllEvenTenPoint.CoordinateExclusion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false }] }

end Reg.D5.S3.Geometry.LineAllEvenTenPoint.CoordinateExclusion
