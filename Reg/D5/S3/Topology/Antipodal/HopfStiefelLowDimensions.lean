import D5.S3.Topology.Antipodal.HopfStiefelLowDimensions
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Topology.Antipodal.HopfStiefelLowDimensions

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Topology.Antipodal.HopfStiefelLowDimensions
open _root_.Reg.Support

noncomputable section

private abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Bilinear (a b k : ℕ) :=
  Coordinates a →ₗ[ℝ] Coordinates b →ₗ[ℝ] Coordinates k

private abbrev signature (a b k : ℕ) : Signature :=
  UniverseSingleReadout.signature Unit (fun _ => Bilinear a b k)
    (fun _ => Coordinates a → Coordinates b → Coordinates k)

private def actual (a b k : ℕ) : Realization (signature a b k) :=
  realize (signature a b k) (fun _ _ B x y => B x y) (fun e => nomatch e)

private def rejected (a b k : ℕ) (i : Fin k) : Realization (signature a b k) :=
  realize (signature a b k) (fun _ _ _ _ _ => EuclideanSpace.single i 1) (fun e => nomatch e)

private abbrev arena (a b k : ℕ) : Arena where
  signature := signature a b k
  Law model := ∀ B : Bilinear a b k, ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ model.readout () () B x y = 0

private theorem rejected_law (a b k : ℕ) (i : Fin k) :
    ¬ (arena a b k).Law (rejected a b k i) := by
  intro h
  obtain ⟨_, _, _, _, hz⟩ := h 0
  change EuclideanSpace.single i (1 : ℝ) = (0 : Coordinates k) at hz
  have hnorm := congrArg norm hz
  simp at hnorm

private def coordinateProduct {a b k : ℕ} (i : Fin a) (j : Fin b) (l : Fin k) :
    Bilinear a b k :=
  (EuclideanSpace.proj i).toLinearMap.smulRight
    ((EuclideanSpace.proj j).toLinearMap.smulRight (EuclideanSpace.single l 1))

private theorem coordinate_product_reads_unit {a b k : ℕ} (i : Fin a) (j : Fin b) (l : Fin k) :
    coordinateProduct i j l (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      EuclideanSpace.single l 1 := by
  simp [coordinateProduct]

private theorem dependence {a b k : ℕ} (i : Fin a) (j : Fin b) (l : Fin k) :
    ObservationalDependence (signature a b k) (actual a b k) := by
  intro r
  cases r
  refine ⟨(), 0, coordinateProduct i j l, ?_⟩
  intro h
  let x : Coordinates a := EuclideanSpace.single i 1
  let y : Coordinates b := EuclideanSpace.single j 1
  have he := congrFun (congrFun h x) y
  change (0 : Bilinear a b k) x y = coordinateProduct i j l x y at he
  have hn := congrArg norm he
  simp [x, y, coordinate_product_reads_unit] at hn

private abbrev arena356 : Arena where
  signature := signature 3 5 6
  Law model :=
    let evaluate := model.readout () ()
    ∀ B : Bilinear 3 5 6, ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ evaluate B x y = 0

def source356 : Registration arena356 (type_of% @product_zero_obstruction_3_5_6) where
  actual := actual 3 5 6
  bridge := Iff.rfl
  variation := ⟨product_zero_obstruction_3_5_6, rejected 3 5 6 0, rejected_law 3 5 6 0⟩
  sensitivity := UniverseSingleReadout.sensitivity arena356.Law (actual 3 5 6)
    (rejected 3 5 6 0) (rejected_law 3 5 6 0)
  dependence := dependence 0 0 0

private abbrev arena457 : Arena where
  signature := signature 4 5 7
  Law model :=
    let evaluate := model.readout () ()
    ∀ B : Bilinear 4 5 7, ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ evaluate B x y = 0

def source457 : Registration arena457 (type_of% @product_zero_obstruction_4_5_7) where
  actual := actual 4 5 7
  bridge := Iff.rfl
  variation := ⟨product_zero_obstruction_4_5_7, rejected 4 5 7 0, rejected_law 4 5 7 0⟩
  sensitivity := UniverseSingleReadout.sensitivity arena457.Law (actual 4 5 7)
    (rejected 4 5 7 0) (rejected_law 4 5 7 0)
  dependence := dependence 0 0 0

def audit356 : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@product_zero_obstruction_3_5_6) (Realization (signature 3 5 6)) Unit Unit where
  unitName := `D5.S3.Topology.Antipodal.HopfStiefelLowDimensions.product_zero_obstruction_3_5_6.audit
  realizationName := `Reg.D5.S3.Topology.Antipodal.HopfStiefelLowDimensions.source356
  realizationSource := none
  generated := false
  arena := .source ⟨arena356⟩
  objectArena := .source ⟨arena356⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena356 ⟨source356⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature 3 5 6) (fun _ _ B x y => B x y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Antipodal.HopfStiefelLowDimensions
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def audit457 : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@product_zero_obstruction_4_5_7) (Realization (signature 4 5 7)) Unit Unit where
  unitName := `D5.S3.Topology.Antipodal.HopfStiefelLowDimensions.product_zero_obstruction_4_5_7.audit
  realizationName := `Reg.D5.S3.Topology.Antipodal.HopfStiefelLowDimensions.source457
  realizationSource := none
  generated := false
  arena := .source ⟨arena457⟩
  objectArena := .source ⟨arena457⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena457 ⟨source457⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature 4 5 7) (fun _ _ B x y => B x y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Antipodal.HopfStiefelLowDimensions
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Topology.Antipodal.HopfStiefelLowDimensions
