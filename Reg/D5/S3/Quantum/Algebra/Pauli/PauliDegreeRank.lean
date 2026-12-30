import D5.S3.Quantum.Algebra.Pauli.PauliDegreeRank
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Dependent readout registrations for the sharp Pauli degree-rank statements. -/

namespace Reg.D5.S3.Quantum.Algebra.Pauli.PauliDegreeRank
open _root_.D5.S3.Quantum.Algebra.Pauli.PauliDegreeRank
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun _ => ℕ) (fun _ => ℕ)
private def actual : Realization signature :=
  realize signature (fun _ d n => 2^(n-d)) (fun e => nomatch e)
private def tooLarge : Realization signature :=
  realize signature (fun _ d n => 2^(n-d)+1) (fun e => nomatch e)
private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)
private theorem depends : ObservationalDependence signature actual := by
  intro role
  refine ⟨0,0,1,?_⟩
  change (2 : ℕ)^(0-0) ≠ 2^(1-0)
  norm_num

private abbrev lowerArena : Arena where
  signature := signature
  Law R := ∀ (n d : ℕ) (M : RegisterMatrix n), HasDegree d M → M ≠ 0 →
    R.readout () d n ≤ M.rank
private theorem lowerRejected : ¬ lowerArena.Law tooLarge := by
  intro h
  obtain ⟨M,hM,hne,hr⟩ := exists_sharp_degree_rank 0 0 (by decide)
  have hb := h 0 0 M hM hne
  change (2 : ℕ)^(0-0)+1 ≤ M.rank at hb
  rw [hr] at hb
  norm_num at hb

def lowerFamily : Registration lowerArena (type_of% @rank_lower_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rank_lower_bound,tooLarge,lowerRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ lowerRejected
  dependence := depends

private abbrev sharpArena : Arena where
  signature := signature
  Law R := ∀ n d : ℕ, d ≤ n → ∃ M : RegisterMatrix n,
    HasDegree d M ∧ M ≠ 0 ∧ M.rank=R.readout () d n
private theorem sharpRejected : ¬ sharpArena.Law zeroReadout := by
  intro h
  obtain ⟨M,hM,hne,hr⟩ := h 0 0 (by decide)
  have hb := rank_lower_bound 0 0 M hM hne
  change M.rank=0 at hr
  rw [hr] at hb
  norm_num at hb

def sharpFamily : Registration sharpArena (type_of% @exists_sharp_degree_rank) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_sharp_degree_rank,zeroReadout,sharpRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ sharpRejected
  dependence := depends

def lowerAudit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@rank_lower_bound) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.Pauli.PauliDegreeRank.rank_lower_bound.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.Pauli.PauliDegreeRank.lowerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨lowerArena⟩
  objectArena := .source ⟨lowerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lowerArena ⟨lowerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d n => 2^(n-d)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.Pauli.PauliDegreeRank
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def sharpAudit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@exists_sharp_degree_rank) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Algebra.Pauli.PauliDegreeRank.exists_sharp_degree_rank.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.Pauli.PauliDegreeRank.sharpFamily
  realizationSource := none
  generated := false
  arena := .source ⟨sharpArena⟩
  objectArena := .source ⟨sharpArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sharpArena ⟨sharpFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d n => 2^(n-d)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.Pauli.PauliDegreeRank
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.Pauli.PauliDegreeRank
