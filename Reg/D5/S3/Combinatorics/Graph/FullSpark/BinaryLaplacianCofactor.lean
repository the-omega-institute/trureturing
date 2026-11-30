import D5.S3.Combinatorics.Graph.FullSpark.BinaryLaplacianCofactor
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Reg.Support.DependentFamily

/-! Source-bound observations of matrix rank and feasible binary ranks. -/

namespace Reg.D5.S3.Combinatorics.Graph.FullSpark.BinaryLaplacianCofactor

open LeanInformationAudit
open _root_.D5.FullSpark
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators Matrix

noncomputable section

universe uK uR uC u

private theorem sensitivity_of_rejection {arena : Arena}
    [Subsingleton arena.signature.Role] [IsEmpty arena.signature.Anchor]
    (actual bad : Realization arena.signature) (hbad : ¬ arena.Law bad) :
    Sensitivity arena actual := by
  refine ⟨fun i => ⟨bad, fun j hj => (hj (Subsingleton.elim j i)).elim, ?_, hbad⟩,
    fun e => isEmptyElim e⟩
  funext e
  exact isEmptyElim e

set_option linter.checkUnivs false in
abbrev matrixSignature : Signature where
  Params := Σ K : Type uK, Σ _ : Type uR, Σ C : Type uC, Σ _ : Field K, Fintype C
  State p := Matrix p.2.1 p.2.2.1 p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

set_option linter.checkUnivs false in
abbrev matrixArena : Arena where
  signature := matrixSignature.{uK,uR,uC}
  Law R := ∀ {K : Type uK} {Row : Type uR} {Col : Type uC}
    [field : Field K] [Fintype Row] [col : Fintype Col] [DecidableEq Col]
    (A : Matrix Row Col K) (r : Row) (c : Col)
    (_hrow : ∀ i, ∑ j, A i j = 0) (_hcol : ∀ j, ∑ i, A i j = 0),
    (A.submatrix (Subtype.val : {i : Row // i ≠ r} → Row)
      (Subtype.val : {j : Col // j ≠ c} → Col)).rank =
      R.readout () ⟨K, Row, Col, field, col⟩ A

def matrixActual : Realization matrixSignature.{uK,uR,uC} :=
  realize matrixSignature
    (fun _ p A => @Matrix.rank _ _ _ p.2.2.2.2 p.2.2.2.1.toSemifield.toCommSemiring A)
    (fun e => nomatch e)

def matrixBad : Realization matrixSignature.{uK,uR,uC} :=
  realize matrixSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem matrix_rejected : ¬ matrixArena.{uK,uR,uC}.Law matrixBad := by
  intro law
  let K := ULift.{uK} (ZMod 2)
  let Row := ULift.{uR} Unit
  let Col := ULift.{uC} Unit
  have hr (_ : Row) : (∑ _ : Col, (0 : K)) = 0 := Finset.sum_const_zero
  have hc (_ : Col) : (∑ _ : Row, (0 : K)) = 0 := Finset.sum_const_zero
  have h := law (0 : Matrix Row Col K) ⟨()⟩ ⟨()⟩ hr hc
  change (Matrix.submatrix (0 : Matrix Row Col K) _ _).rank = 1 at h
  simp at h

def matrixEvidence :
    Registration matrixArena.{uK,uR,uC}
      (type_of% (@Matrix.rank_delete_row_column_of_sum_eq_zero.{uK,uR,uC})) where
  actual := matrixActual
  bridge := Iff.rfl
  variation := ⟨@Matrix.rank_delete_row_column_of_sum_eq_zero.{uK,uR,uC},
    matrixBad, matrix_rejected⟩
  sensitivity := sensitivity_of_rejection (arena := matrixArena) matrixActual matrixBad matrix_rejected
  dependence := by
    intro _
    let K := ULift.{uK} (ZMod 2)
    let Row := ULift.{uR} Unit
    let Col := ULift.{uC} Unit
    let rowEquiv : Unit ≃ Row := Equiv.ulift.symm
    let colEquiv : Unit ≃ Col := Equiv.ulift.symm
    let A := Matrix.reindex rowEquiv colEquiv (1 : Matrix Unit Unit K)
    refine ⟨⟨K, Row, Col, inferInstance, inferInstance⟩, 0, A, ?_⟩
    change (0 : Matrix Row Col K).rank ≠ A.rank
    rw [Matrix.rank_zero, Matrix.rank_reindex, Matrix.rank_one]
    simp

def matrixRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Matrix.rank_delete_row_column_of_sum_eq_zero.{uK,uR,uC})
      (Realization matrixSignature.{uK,uR,uC}) Unit Unit where
  unitName := `Matrix.rank_delete_row_column_of_sum_eq_zero.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.FullSpark.BinaryLaplacianCofactor.matrixEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨matrixArena⟩
  objectArena := .source ⟨matrixArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source matrixArena ⟨matrixEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matrixSignature
    (fun _ p A => @Matrix.rank _ _ _ p.2.2.2.2 p.2.2.2.1.toSemifield.toCommSemiring A)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.FullSpark.BinaryLaplacianCofactor
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev cofactorSignature : Signature where
  Params := Σ V : Type u, Fintype V
  State p := Matrix p.1 p.1 (ZMod 2)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev cofactorArena : Arena where
  signature := cofactorSignature.{u}
  Law R := ∀ {V : Type u} [f : Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V),
    ((G.lapMatrix (ZMod 2)).submatrix
      (Subtype.val : {i : V // i ≠ v} → V) Subtype.val).det ≠ 0 ↔
    R.readout () ⟨V, f⟩ (G.lapMatrix (ZMod 2)) = Fintype.card V - 1

def cofactorActual : Realization cofactorSignature.{u} :=
  realize cofactorSignature (fun _ p A => @Matrix.rank _ _ _ p.2 inferInstance A)
    (fun e => nomatch e)

def cofactorBad : Realization cofactorSignature.{u} :=
  realize cofactorSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem cofactor_rejected : ¬ cofactorArena.{u}.Law cofactorBad := by
  classical
  intro law
  let V := ULift.{u} (Fin 2)
  let v : V := ⟨0⟩
  letI : Nonempty {i : V // i ≠ v} :=
    ⟨⟨⟨1⟩, fun h => (by decide : (1 : Fin 2) ≠ 0) (congrArg ULift.down h)⟩⟩
  have h := (law (⊥ : SimpleGraph V) v).mpr (by simp [cofactorBad, realize, V])
  simp at h

def cofactorEvidence :
    Registration cofactorArena.{u} (type_of% (@binary_laplacian_cofactor_ne_zero_iff.{u})) where
  actual := cofactorActual
  bridge := Iff.rfl
  variation := ⟨@binary_laplacian_cofactor_ne_zero_iff.{u}, cofactorBad, cofactor_rejected⟩
  sensitivity := sensitivity_of_rejection (arena := cofactorArena) cofactorActual cofactorBad
    cofactor_rejected
  dependence := by
    classical
    intro _
    let V := ULift.{u} Unit
    refine ⟨⟨V, inferInstance⟩, (0 : Matrix V V (ZMod 2)), 1, ?_⟩
    change (0 : Matrix V V (ZMod 2)).rank ≠ (1 : Matrix V V (ZMod 2)).rank
    simp [V]

def cofactorRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@binary_laplacian_cofactor_ne_zero_iff.{u})
      (Realization cofactorSignature.{u}) Unit Unit where
  unitName := `D5.FullSpark.binary_laplacian_cofactor_ne_zero_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.FullSpark.BinaryLaplacianCofactor.cofactorEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨cofactorArena⟩
  objectArena := .source ⟨cofactorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cofactorArena ⟨cofactorEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cofactorSignature
    (fun _ p A => @Matrix.rank _ _ _ p.2 inferInstance A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.FullSpark.BinaryLaplacianCofactor
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev minimumSignature : Signature where
  Params := Σ V : Type u, Fintype V
  State p := SimpleGraph p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Set ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

open scoped Classical in
abbrev minimumArena : Arena where
  signature := minimumSignature.{u}
  Law R := ∀ {V : Type u} [f : Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V),
    let rank := if G = ⊥ then 0 else if G = ⊤ then 1 else
      if ((G.lapMatrix (ZMod 2)).submatrix
        (Subtype.val : {i : V // i ≠ v} → V) Subtype.val).det = 1 then
        Fintype.card V - 1 else Fintype.card V
    minimumRank G (ZMod 2) = rank ∧ IsLeast (R.readout () ⟨V, f⟩ G) rank

def minimumActual : Realization minimumSignature.{u} :=
  realize minimumSignature (fun _ p G => @feasibleRanks _ p.2 G (ZMod 2) inferInstance)
    (fun e => nomatch e)

def minimumBad : Realization minimumSignature.{u} :=
  realize minimumSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem minimum_rejected : ¬ minimumArena.{u}.Law minimumBad := by
  classical
  intro law
  exact (law (⊥ : SimpleGraph (ULift.{u} (Fin 2))) ⟨0⟩).2.1

def minimumEvidence :
    Registration minimumArena.{u} (type_of% (@binary_minimum_rank_cofactor.{u})) where
  actual := minimumActual
  bridge := Iff.rfl
  variation := ⟨@binary_minimum_rank_cofactor.{u}, minimumBad, minimum_rejected⟩
  sensitivity := sensitivity_of_rejection (arena := minimumArena) minimumActual minimumBad
    minimum_rejected
  dependence := by
    classical
    intro _
    let V := ULift.{u} (Fin 2)
    let v : V := ⟨0⟩
    have hedge : (⊤ : SimpleGraph V).Adj v ⟨1⟩ := by
      intro h
      exact (by decide : (0 : Fin 2) ≠ 1) (congrArg ULift.down h)
    have hne : (⊤ : SimpleGraph V) ≠ ⊥ :=
      SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨_, _, hedge⟩
    have hbot : IsLeast (feasibleRanks (⊥ : SimpleGraph V) (ZMod 2)) 0 := by
      simpa using (binary_minimum_rank_cofactor (⊥ : SimpleGraph V) v).2
    have htop : IsLeast (feasibleRanks (⊤ : SimpleGraph V) (ZMod 2)) 1 := by
      simpa [hne] using (binary_minimum_rank_cofactor (⊤ : SimpleGraph V) v).2
    refine ⟨⟨V, inferInstance⟩, ⊥, ⊤, ?_⟩
    change feasibleRanks (⊥ : SimpleGraph V) (ZMod 2) ≠
      feasibleRanks (⊤ : SimpleGraph V) (ZMod 2)
    intro h
    rw [h] at hbot
    exact Nat.zero_ne_one (hbot.unique htop)

def minimumRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@binary_minimum_rank_cofactor.{u}) (Realization minimumSignature.{u}) Unit Unit where
  unitName := `D5.FullSpark.binary_minimum_rank_cofactor.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.FullSpark.BinaryLaplacianCofactor.minimumEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨minimumArena⟩
  objectArena := .source ⟨minimumArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source minimumArena ⟨minimumEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize minimumSignature
    (fun _ p G => @feasibleRanks _ p.2 G (ZMod 2) inferInstance) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.FullSpark.BinaryLaplacianCofactor
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.FullSpark.BinaryLaplacianCofactor
