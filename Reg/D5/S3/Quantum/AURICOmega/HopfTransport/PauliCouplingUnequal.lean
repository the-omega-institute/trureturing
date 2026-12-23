import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal

/-! The attaining Bell-weight bound depends on both prescribed marginals. -/

open Convexity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal

abbrev Law := StdSimplex ℝ (Fin 4)

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Law (fun _ => Law) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ P R =>
    max 0 (Finset.univ.sup' Finset.univ_nonempty (fun i => P.weights i) +
      Finset.univ.sup' Finset.univ_nonempty (fun j => R.weights j) - 3/2)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law readout := ∀ (P R : Law),
    let negativity (m : JointTable) :=
      max 0 (Finset.univ.sup' Finset.univ_nonempty (xorWeight m) - 1/2)
    let optimum := readout.readout () P R
    (∀ m, HasMarginals P.weights R.weights m → optimum ≤ negativity m) ∧
    ∃ m, HasMarginals P.weights R.weights m ∧ negativity m = optimum

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let P : Law := StdSimplex.single 0
  obtain ⟨m, _, hm⟩ := (h P P).2
  change max 0 (Finset.univ.sup' Finset.univ_nonempty (xorWeight m) - 1/2) = -1 at hm
  have hnonneg := le_max_left (0 : ℝ) (Finset.univ.sup' Finset.univ_nonempty (xorWeight m) - 1/2)
  rw [hm] at hnonneg
  norm_num at hnonneg

private def halfLaw : Law where
  weights := Finsupp.single 0 (1/2) + Finsupp.single 1 (1/2)
  nonneg := by
    intro i
    fin_cases i <;> norm_num [Finsupp.add_apply, Finsupp.single_apply]
  total := by
    rw [Finsupp.sum_fintype _ _ (by intro; rfl)]
    norm_num [Fin.sum_univ_four, Finsupp.add_apply, Finsupp.single_apply]

private theorem max_single : Finset.univ.sup' Finset.univ_nonempty
    (fun i => (StdSimplex.single (R := ℝ) (0 : Fin 4)).weights i) = 1 := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    fin_cases i <;> norm_num [StdSimplex.single, Finsupp.single_apply]
  · calc
      1 = (StdSimplex.single (R := ℝ) (0 : Fin 4)).weights 0 := by
        norm_num [StdSimplex.single, Finsupp.single_apply]
      _ ≤ _ := Finset.le_sup' _ (Finset.mem_univ (0 : Fin 4))

private theorem max_half : Finset.univ.sup' Finset.univ_nonempty (fun i => halfLaw.weights i) = 1/2 := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    fin_cases i <;> norm_num [halfLaw, Finsupp.add_apply, Finsupp.single_apply]
  · calc
      1/2 = halfLaw.weights 0 := by
        norm_num [halfLaw, Finsupp.add_apply, Finsupp.single_apply]
      _ ≤ _ := Finset.le_sup' _ (Finset.mem_univ (0 : Fin 4))

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  let P : Law := StdSimplex.single 0
  refine ⟨P, P, halfLaw, ?_⟩
  change max 0 ((Finset.univ.sup' Finset.univ_nonempty (fun i => P.weights i)) +
      (Finset.univ.sup' Finset.univ_nonempty (fun i => P.weights i)) - 3/2) ≠
    max 0 ((Finset.univ.sup' Finset.univ_nonempty (fun i => P.weights i)) +
      (Finset.univ.sup' Finset.univ_nonempty (fun i => halfLaw.weights i)) - 3/2)
  dsimp only [P]
  rw [max_single, max_half]
  norm_num

def source : Registration arena (type_of% @minimum_bell_weight_negativity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@minimum_bell_weight_negativity, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@minimum_bell_weight_negativity) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ P R =>
    max 0 (Finset.univ.sup' Finset.univ_nonempty (fun i => P.weights i) +
      Finset.univ.sup' Finset.univ_nonempty (fun j => R.weights j) - 3/2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }


namespace ColumnShift

private abbrev Coordinates := Σ _ : Fin 4, Σ _ : Fin 4, Fin 4

abbrev shiftSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Coordinates (fun _ => JointTable) (fun _ => ℝ)

def actual : Realization shiftSignature :=
  realize shiftSignature (fun _ p m => m p.2.1 (p.2.2 ^^^ p.1)) (fun e => nomatch e)

def rejected : Realization shiftSignature :=
  realize shiftSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := shiftSignature
  Law readout := ∀ {p r : Fin 4 → ℝ} {m : JointTable} (_ : HasMarginals p r m) (k : Fin 4),
    HasMarginals p (fun j => r (j ^^^ k)) (fun i j => readout.readout () ⟨k, i, j⟩ m)

private def point (column : Fin 4) : JointTable :=
  fun i j => if i = 0 ∧ j = column then 1 else 0

private theorem point_marginals (column : Fin 4) :
    HasMarginals (fun i => if i = 0 then 1 else 0)
      (fun j => if j = column then 1 else 0) (point column) := by
  refine ⟨fun i j => by simp [point]; positivity, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0 <;> simp [point, hi]
  · intro j
    by_cases hj : j = column
    · simp [point, hj]
    · simp [point, hj]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hrow := (h (point_marginals 0) 1).2.1 0
  change (∑ _j : Fin 4, (0 : ℝ)) = (if (0 : Fin 4) = 0 then 1 else 0) at hrow
  norm_num at hrow

private theorem dependence : ObservationalDependence shiftSignature actual := by
  intro role
  refine ⟨⟨1, 0, 1⟩, point 0, point 1, ?_⟩
  change point 0 0 ((1 : Fin 4) ^^^ 1) ≠ point 1 0 ((1 : Fin 4) ^^^ 1)
  have hxor : (1 : Fin 4) ^^^ 1 = 0 := rfl
  norm_num [hxor, point]

def source : Registration arena (type_of% @shift_columns) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@shift_columns, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shift_columns) (Realization shiftSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal.ColumnShift.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal.ColumnShift.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize shiftSignature (fun _ p m => m p.2.1 (p.2.2 ^^^ p.1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
    definition := none
    coordinates := #[4, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end ColumnShift

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
