import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Dynamics.LaplacianLazinessDoubleStarRefutation
import Reg.Support.DependentFamily

/-! Source-specific registration of the shared Laplacian certificate theorems. -/

namespace Reg.D5.S3.Quantum.Dynamics.LaplacianLazinessDoubleStarRefutation
open _root_.D5.S3.Quantum.Dynamics.LaplacianLazinessDoubleStarRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix
noncomputable section

namespace MatrixPowerTable

/-- Observe the matrix operand in the power on the conclusion's left side. -/
abbrev signature : Signature where
  Params := ℕ
  State n := Matrix (Fin n) (Fin n) ℤ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ n := Matrix (Fin n) (Fin n) ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ L => L) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ {n d : ℕ} {L : Matrix (Fin n) (Fin n) ℤ}
    (table : Fin (d + 1) → Matrix (Fin n) (Fin n) ℤ)
    (_hzero : table 0 = 1)
    (_hstep : ∀ k : Fin d, table k.succ = table k.castSucc * L)
    (k : ℕ) (hk : k < d+1), (O.readout () n L)^k = table ⟨k, hk⟩

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h (n := 1) (d := 1) (L := 1) (fun _ => 1) rfl
    (fun _ => by simp) 1 (by decide)
  have entry := congrFun (congrFun bad 0) 0
  norm_num [rejected, realize] at entry

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨1, 0, 1, ?_⟩
  intro h
  have entry := congrFun (congrFun h 0) 0
  change (0 : ℤ) = 1 at entry
  exact zero_ne_one entry

def source_registration : Registration arena (type_of% (@matrix_pow_eq_table)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨matrix_pow_eq_table, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j h
      exact (h (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@matrix_pow_eq_table) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Dynamics.LaplacianLazinessDoubleStarRefutation.MatrixPowerTable.unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.LaplacianLazinessDoubleStarRefutation.MatrixPowerTable.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.LaplacianLazinessDoubleStarRefutation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end MatrixPowerTable

namespace IntegerCertificate

/-- Observe the certified integer moment value in the conclusion. -/
abbrev signature : Signature where
  Params := ℕ
  State _ := ℤ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ moment => moment) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ moment => moment + 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ {n d e b w : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (K : Matrix (Fin d) (Fin d) ℤ) (q : Fin e → ℤ) (B : Fin b → ℤ)
    (W : Fin w → ℤ) (scale moment : ℤ)
    (_hq : polynomial q (G.lapMatrix ℤ) = 0)
    (_hoff : ∀ x y : ℝ, (x-y) * pairPolynomial K x y =
      polynomial q x * polynomial B y - polynomial q y * polynomial B x)
    (_hdiag : ∀ x : ℝ, pairPolynomial K x x = (scale : ℝ) + polynomial q x * polynomial W x)
    (_hmoment : momentSum (G.lapMatrix ℤ) K = moment),
    (scale : ℝ) * laziness G = (O.readout () n moment : ℝ)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h (n := 0) (d := 0) (e := 0) (b := 0) (w := 0)
    (⊥ : SimpleGraph (Fin 0)) 0 0 0 0 0 0
    (by simp [polynomial]) (by simp [polynomial, pairPolynomial])
    (by simp [polynomial, pairPolynomial]) (by simp [momentSum])
  norm_num [rejected, realize] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨0, 0, 1, ?_⟩
  norm_num [actual, realize]

def source_registration : Registration arena (type_of% (@laziness_of_integer_certificate)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨laziness_of_integer_certificate, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j h
      exact (h (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@laziness_of_integer_certificate) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Dynamics.LaplacianLazinessDoubleStarRefutation.IntegerCertificate.unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.LaplacianLazinessDoubleStarRefutation.IntegerCertificate.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.LaplacianLazinessDoubleStarRefutation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end IntegerCertificate
end
end Reg.D5.S3.Quantum.Dynamics.LaplacianLazinessDoubleStarRefutation
