import D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix

open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit
open Finset

noncomputable section

private def pole : Row → ℝ := fun i => if i = 0 then 1 else 0

private theorem pole_radius_pos : 0 < densityRadius pole := by
  norm_num [densityRadius, radiusSq, populations, pole, Fin.sum_univ_three]

namespace Trace

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => Mat) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => A.trace) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (f : QubitFamily) (v : Row → ℝ), r.readout () () (density f v) = 1

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  simpa [erased, realize] using h (.row 0) 0

def family : Registration arena (type_of% @density_trace) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@density_trace, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    norm_num [actual, realize, Matrix.trace_one]

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@density_trace) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.density_trace.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix.Trace.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => A.trace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Trace

namespace Purity

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => Mat) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => A.trace) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (f : QubitFamily) (v : Row → ℝ),
    r.readout () () (density f v * density f v) = purity (populations v)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have h₀ := h (.row 0) 0
  norm_num [erased, realize, purity, radiusSq, populations] at h₀

def family : Registration arena (type_of% @density_purity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@density_purity, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    norm_num [actual, realize, Matrix.trace_one]

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@density_purity) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.density_purity.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix.Purity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => A.trace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Purity

namespace Frame

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => Mat) (fun _ => Mat)

private def actual : Realization signature :=
  realize signature (fun _ _ A => A.transpose) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ j : Row, r.readout () () (vertexFrame j) * vertexFrame j = 1

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  exact (zero_ne_one : (0 : Mat) ≠ 1) (by simpa [erased, realize] using h 0)

def family : Registration arena (type_of% @vertexFrame_orthonormal) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@vertexFrame_orthonormal, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    exact ⟨(), 0, 1, by simp [actual, realize]⟩

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@vertexFrame_orthonormal) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.vertexFrame_orthonormal.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix.Frame.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => A.transpose) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Frame

namespace Coefficients

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => Mat) (fun _ => Matrix (Fin 3) (Fin 3) ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => coefficientMatrix A) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (f : QubitFamily) (v : Row → ℝ) (a b : Fin 3),
    r.readout () () (density f v) a b = ∑ i, if f.cell i = (a, b) then v i else 0

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let f := QubitFamily.row 0
  have e := h f pole (f.cell 0).1 (f.cell 0).2
  rw [← coefficientMatrix_density, coefficientMatrix_density_cell] at e
  simp only [erased, realize, pole] at e
  exact (zero_ne_one : (0 : ℝ) ≠ 1) e

def family : Registration arena (type_of% @coefficientMatrix_density) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coefficientMatrix_density, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), density (.row 0) 0, density (.row 0) pole, ?_⟩
    intro h
    have e := congrFun (congrFun h ((QubitFamily.row 0).cell 0).1)
      ((QubitFamily.row 0).cell 0).2
    change coefficientMatrix (density (.row 0) 0) _ _ =
      coefficientMatrix (density (.row 0) pole) _ _ at e
    rw [coefficientMatrix_density_cell, coefficientMatrix_density_cell] at e
    norm_num [pole] at e

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@coefficientMatrix_density) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.coefficientMatrix_density.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix.Coefficients.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => coefficientMatrix A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Coefficients

namespace FamilyCell

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => Mat) (fun _ => Matrix (Fin 3) (Fin 3) ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => coefficientMatrix A) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (f : QubitFamily) (v : Row → ℝ) (i : Row),
    r.readout () () (density f v) (f.cell i).1 (f.cell i).2 = v i

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := h (.row 0) pole 0
  simp only [erased, realize, pole] at e
  exact (zero_ne_one : (0 : ℝ) ≠ 1) e

def family : Registration arena (type_of% @coefficientMatrix_density_cell) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coefficientMatrix_density_cell, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), density (.row 0) 0, density (.row 0) pole, ?_⟩
    intro h
    have e := congrFun (congrFun h ((QubitFamily.row 0).cell 0).1)
      ((QubitFamily.row 0).cell 0).2
    change coefficientMatrix (density (.row 0) 0) _ _ =
      coefficientMatrix (density (.row 0) pole) _ _ at e
    rw [coefficientMatrix_density_cell, coefficientMatrix_density_cell] at e
    norm_num [pole] at e

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@coefficientMatrix_density_cell) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.coefficientMatrix_density_cell.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix.FamilyCell.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => coefficientMatrix A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FamilyCell

namespace Dephase

private abbrev signature : Signature :=
  SingleDependentReadout.signature (QubitFamily) (fun _ => Row → ℝ) (fun _ => Mat)

private def actual : Realization signature :=
  realize signature (fun _ f v => density f v) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (c : ℝ) (j : Row) (f : QubitFamily) (v : Row → ℝ),
    frameDephase c j (density f v) =
      r.readout () f (fun i => (if j = i then 1 else c) * v i)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := h 1 0 (.row 0) 0
  have et := congrArg Matrix.trace e
  simp [erased, realize, frameDephase, density_trace] at et

def family : Registration arena (type_of% @frameDephase_density) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@frameDephase_density, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(.row 0), 0, pole, ?_⟩
    intro h
    change density (.row 0) 0 = density (.row 0) pole at h
    have e := congrArg (fun A => coefficientMatrix A
      ((QubitFamily.row 0).cell 0).1 ((QubitFamily.row 0).cell 0).2) h
    simp only [coefficientMatrix_density_cell] at e
    norm_num [pole] at e

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@frameDephase_density) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.frameDephase_density.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix.Dephase.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ f v => density f v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Dephase

namespace Beat

private abbrev signature : Signature :=
  SingleDependentReadout.signature (QubitFamily) (fun _ => Row → ℝ) (fun _ => Mat)

private def actual : Realization signature :=
  realize signature (fun _ f v => density f v) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (j : Row) (f : QubitFamily) (v : Row → ℝ),
    squareNormalize (frameDephase criticalRetention j (density f v)) =
      r.readout () f (blochBeat j v)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := h 0 (.row 0) 0
  rw [physical_blochBeat] at e
  have et := congrArg Matrix.trace e
  simp [erased, realize, density_trace] at et

def family : Registration arena (type_of% @physical_blochBeat) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@physical_blochBeat, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(.row 0), 0, pole, ?_⟩
    intro h
    change density (.row 0) 0 = density (.row 0) pole at h
    have e := congrArg (fun A => coefficientMatrix A
      ((QubitFamily.row 0).cell 0).1 ((QubitFamily.row 0).cell 0).2) h
    simp only [coefficientMatrix_density_cell] at e
    norm_num [pole] at e

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@physical_blochBeat) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.physical_blochBeat.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix.Beat.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ f v => density f v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Beat

namespace CharacteristicPolynomial

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => Mat) (fun _ => Polynomial ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => A.charpoly) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (f : QubitFamily) (v : Row → ℝ) (_ : 0 < densityRadius v),
    r.readout () () (density f v) =
      (Polynomial.X - Polynomial.C ((1 + densityRadius v) / 4)) ^ 2 *
      (Polynomial.X - Polynomial.C ((1 - densityRadius v) / 4)) ^ 2

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := h (.row 0) pole pole_radius_pos
  have hn := mul_ne_zero
    (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero ((1 + densityRadius pole) / 4)))
    (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero ((1 - densityRadius pole) / 4)))
  exact hn e.symm

def family : Registration arena (type_of% @density_charpoly) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@density_charpoly, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    intro h
    have e := congrArg (fun p : Polynomial ℝ => p.eval 0) h
    norm_num [actual, realize, Matrix.charpoly_zero, Matrix.charpoly_one] at e

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@density_charpoly) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.density_charpoly.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix.CharacteristicPolynomial.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => A.charpoly) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CharacteristicPolynomial

namespace Hermitian

private abbrev signature : Signature :=
  SingleDependentReadout.signature (QubitFamily) (fun _ => Row → ℝ) (fun _ => Mat)

private def actual : Realization signature :=
  realize signature (fun _ f v => density f v) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => Matrix.single 0 1 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (f : QubitFamily) (v : Row → ℝ), (r.readout () f v).IsHermitian

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := h (.row 0) 0
  change (Matrix.single 0 1 (1 : ℝ) : Mat).IsHermitian at e
  have entry := congrFun (congrFun e 0) 1
  norm_num [Matrix.conjTranspose_apply, Matrix.single_apply] at entry

def family : Registration arena (type_of% @density_isHermitian) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@density_isHermitian, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(.row 0), 0, pole, ?_⟩
    intro h
    change density (.row 0) 0 = density (.row 0) pole at h
    have e := congrArg (fun A => coefficientMatrix A
      ((QubitFamily.row 0).cell 0).1 ((QubitFamily.row 0).cell 0).2) h
    simp only [coefficientMatrix_density_cell] at e
    norm_num [pole] at e

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@density_isHermitian) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.density_isHermitian.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix.Hermitian.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ f v => density f v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Hermitian

namespace Positivity

private abbrev signature : Signature :=
  SingleDependentReadout.signature (QubitFamily) (fun _ => Row → ℝ) (fun _ => Mat)

private def actual : Realization signature :=
  realize signature (fun _ f v => density f v) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (f : QubitFamily) (v : Row → ℝ),
    (r.readout () f v).PosSemidef ↔ physical (populations v)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := (h (.row 0) (2 • pole)).mp (show (0 : Mat).PosSemidef from Matrix.PosSemidef.zero)
  have bound := e.2
  norm_num [radiusSq, populations, pole, Fin.sum_univ_three] at bound

def family : Registration arena (type_of% @density_posSemidef_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@density_posSemidef_iff, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(.row 0), 0, pole, ?_⟩
    intro h
    change density (.row 0) 0 = density (.row 0) pole at h
    have e := congrArg (fun A => coefficientMatrix A
      ((QubitFamily.row 0).cell 0).1 ((QubitFamily.row 0).cell 0).2) h
    simp only [coefficientMatrix_density_cell] at e
    norm_num [pole] at e

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@density_posSemidef_iff) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.density_posSemidef_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix.Positivity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ f v => density f v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Positivity

end
end Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix
