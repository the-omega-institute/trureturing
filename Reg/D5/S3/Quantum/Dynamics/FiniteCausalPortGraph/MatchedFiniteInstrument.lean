import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Quantum.Dynamics.FiniteCausalPortGraph.MatchedFiniteInstrument

open LeanInformationAudit
open scoped BigOperators Matrix
open _root_.D5.S3.Quantum.Dynamics.FiniteCausalPortGraph (State Instrument branch)
open _root_.D5.S3.Quantum.Dynamics.FiniteCausalPortGraph.MatchedFiniteInstrument
open _root_.D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf (MatrixMap)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)

namespace Reg.D5.S3.Quantum.Dynamics.FiniteCausalPortGraph.MatchedFiniteInstrument

noncomputable section
universe i o a b i' o'

local notation "krausMap(" K ")" => MatrixMap.of_kraus K K

private abbrev Params :=
  Σ (I : Type i) (O : Type o) (A : Type a) (B : Type b)
    (fi : Fintype I) (fo : Fintype O) (_ : Fintype A) (di : DecidableEq I) (_ : DecidableEq A),
      Σ (J : @Instrument I O fi di fo) (_ : Matrix I A ℂ),
        Fin J.outcomes → Matrix O B ℂ

private abbrev outcomeCount (p : Params.{i,o,a,b}) : Nat :=
  let ⟨_, _, _, _, _, _, _, _, _, J, _, _⟩ := p
  J.outcomes

private abbrev logicalIndices (p : Params.{i,o,a,b}) : Type (max a b) :=
  let ⟨_, _, A, B, _, _, _, _, _, _, _, _⟩ := p
  B × A

private abbrev choiSignature :
    Signature.{max (i+1) (o+1) (a+1) (b+1), 0, 0, max a b, 0} :=
  signature Params.{i,o,a,b} (fun p => Fin (outcomeCount p))
    (fun p => Matrix (logicalIndices p) (logicalIndices p) ℂ)

private def actual : Realization choiSignature.{i,o,a,b} :=
  realize choiSignature (fun _ ⟨_, _, _, _, fi, _, fa, _, da, J, U, V⟩ c =>
    letI := fi
    letI := fa
    letI := da
    (krausMap(fun m => (V c)ᴴ * J.kraus c m * U)).choi_matrix) (fun e => nomatch e)

private def bad : Realization choiSignature.{i,o,a,b} :=
  realize choiSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := choiSignature.{i,o,a,b}
  Law R := ∀ {I : Type i} {O : Type o} {A : Type a} {B : Type b}
    [fi : Fintype I] [fo : Fintype O] [fa : Fintype A] [Fintype B]
    [di : DecidableEq I] [da : DecidableEq A]
    (J : Instrument I O) (U : Matrix I A ℂ) (V : Fin J.outcomes → Matrix O B ℂ)
    {I' : Type i'} {O' : Type o'} [Fintype I'] [Fintype O'] [DecidableEq I'] [DecidableEq B]
    (J' : Instrument I' O') (U' : Matrix I' A ℂ) (V' : Fin J'.outcomes → Matrix O' B ℂ)
    (e : Fin J.outcomes ≃ Fin J'.outcomes)
    (hU : Uᴴ * U = 1) (hV : ∀ c, (V c)ᴴ * V c = 1)
    (hU' : U'ᴴ * U' = 1) (hV' : ∀ c, (V' c)ᴴ * V' c = 1),
    let C := fun a m => (V a)ᴴ * J.kraus a m * U
    let C' := fun b m => (V' b)ᴴ * J'.kraus b m * U'
    let F := fun a => krausMap(C a)
    let F' := fun b => krausMap(C' b)
    ((∀ a, R.readout () ⟨I, O, A, B, fi, fo, fa, di, da, J, U, V⟩ a = (F' (e a)).choi_matrix) ∧
      (∑ a, (F a).choi_matrix.trace) = (Fintype.card A : ℂ)) ↔
    ∃ (L : Instrument A B) (f : Fin J.outcomes ≃ Fin L.outcomes),
      (∀ a (X : State A),
        branch (J.kraus a) (U * X * Uᴴ) =
          V a * branch (L.kraus (f a)) X * (V a)ᴴ ∧
        branch (J'.kraus (e a)) (U' * X * U'ᴴ) =
          V' (e a) * branch (L.kraus (f a)) X * (V' (e a))ᴴ) ∧
      (∀ (L' : Instrument A B) (f' : Fin J.outcomes ≃ Fin L'.outcomes),
        (∀ a (X : State A), branch (J.kraus a) (U * X * Uᴴ) =
          V a * branch (L'.kraus (f' a)) X * (V a)ᴴ) →
        ∀ a, krausMap(L'.kraus (f' a)) = krausMap(L.kraus (f a)))

private abbrev One := ULift.{i} (Fin 1)

private def unitMatrix : Matrix One.{i} One.{o} ℂ := fun _ _ => 1

private theorem unitMatrix_isometry :
    (unitMatrix.{o,a})ᴴ * unitMatrix.{o,a} = 1 := by
  ext x y
  have he : x = y := Subsingleton.elim _ _
  subst y
  simp [unitMatrix, Matrix.mul_apply]

private abbrev sample : Instrument One.{i} One.{o} where
  outcomes := 2
  hidden := 1
  kraus c _ := if c = 0 then unitMatrix else 0
  normalized := by
    rw [Fin.sum_univ_two]
    simpa [Fin.sum_univ_one] using unitMatrix_isometry.{o,i}

private theorem sampleChoi (c : Fin 2) :
    (krausMap(fun m => (unitMatrix.{o,b})ᴴ * sample.{i,o}.kraus c m * unitMatrix.{i,a})).choi_matrix =
      if c = 0 then (fun _ _ => (1 : ℂ) : Matrix (One.{b} × One.{a}) (One.{b} × One.{a}) ℂ) else 0 := by
  by_cases hc : c = 0
  · rw [MatrixMap.choi_of_kraus]
    ext x y
    simp [sample, hc, unitMatrix, Matrix.mul_apply, Matrix.vecMulVec_apply]
  · rw [MatrixMap.choi_of_kraus]
    ext x y
    simp [sample, hc, Matrix.vecMulVec_apply]

private theorem badFails : ¬ arena.{i,o,a,b,i',o'}.Law bad := by
  intro h
  let e : Fin sample.{i,o}.outcomes ≃ Fin sample.{i',o'}.outcomes := Equiv.refl (Fin 2)
  have hl := common_normalized_compression_iff sample.{i,o} unitMatrix.{i,a}
    (fun _ => unitMatrix.{o,b}) sample.{i',o'} unitMatrix.{i',a} (fun _ => unitMatrix.{o',b})
    e unitMatrix_isometry (fun _ => unitMatrix_isometry) unitMatrix_isometry (fun _ => unitMatrix_isometry)
  have hactual := hl.mp (by
    refine ⟨?_, ?_⟩
    · intro c
      change (krausMap(fun m => (unitMatrix.{o,b})ᴴ * sample.{i,o}.kraus c m * unitMatrix.{i,a})).choi_matrix = (krausMap(fun m => (unitMatrix.{o',b})ᴴ * sample.{i',o'}.kraus c m * unitMatrix.{i',a})).choi_matrix
      rw [sampleChoi, sampleChoi]
    · change (∑ c : Fin 2, (krausMap(fun m => (unitMatrix.{o,b})ᴴ * sample.{i,o}.kraus c m * unitMatrix.{i,a})).choi_matrix.trace) = _
      rw [Fin.sum_univ_two, sampleChoi, sampleChoi]
      simp [Matrix.trace, Matrix.diag])
  have rejected := (h sample.{i,o} unitMatrix.{i,a} (fun _ => unitMatrix.{o,b})
    sample.{i',o'} unitMatrix.{i',a} (fun _ => unitMatrix.{o',b}) e unitMatrix_isometry
    (fun _ => unitMatrix_isometry) unitMatrix_isometry (fun _ => unitMatrix_isometry)).mpr hactual
  have hzero := rejected.1 0
  change 0 = (krausMap(fun m => (unitMatrix.{o',b})ᴴ *
    sample.{i',o'}.kraus 0 m * unitMatrix.{i',a})).choi_matrix at hzero
  rw [sampleChoi, if_pos rfl] at hzero
  have eq := congrArg (fun M : Matrix (One.{b} × One.{a}) (One.{b} × One.{a}) ℂ => M (⟨0⟩, ⟨0⟩) (⟨0⟩, ⟨0⟩)) hzero
  exact zero_ne_one eq

private theorem dependence : ObservationalDependence choiSignature.{i,o,a,b} actual := by
  intro _
  refine ⟨⟨One.{i}, One.{o}, One.{a}, One.{b}, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, sample, unitMatrix, fun _ => unitMatrix⟩, 0, 1, ?_⟩
  change (krausMap(fun m => (unitMatrix.{o,b})ᴴ * sample.{i,o}.kraus 0 m * unitMatrix.{i,a})).choi_matrix ≠
    (krausMap(fun m => (unitMatrix.{o,b})ᴴ * sample.{i,o}.kraus 1 m * unitMatrix.{i,a})).choi_matrix
  rw [sampleChoi, sampleChoi, if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0)]
  intro h
  have eq := congrArg (fun M : Matrix (One.{b} × One.{a}) (One.{b} × One.{a}) ℂ => M (⟨0⟩, ⟨0⟩) (⟨0⟩, ⟨0⟩)) h
  exact one_ne_zero eq

private abbrev sourceStatement : Prop :=
  type_of% @common_normalized_compression_iff.{i,o,a,b,i',o'}

private theorem actualBridge :
    sourceStatement.{i,o,a,b,i',o'} ↔ arena.{i,o,a,b,i',o'}.Law actual :=
  Iff.rfl

private theorem choiVariation : Variation arena.{i,o,a,b,i',o'} actual :=
  ⟨@common_normalized_compression_iff.{i,o,a,b,i',o'}, bad, badFails⟩

private theorem choiSensitivity : Sensitivity arena.{i,o,a,b,i',o'} actual :=
  sensitivity arena.Law actual bad badFails

def choiEvidence : Registration arena.{i,o,a,b,i',o'} sourceStatement.{i,o,a,b,i',o'} where
  actual := actual
  bridge := actualBridge
  variation := choiVariation
  sensitivity := choiSensitivity
  dependence := dependence

def choiAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@common_normalized_compression_iff.{i,o,a,b,i',o'})
    (Realization choiSignature.{i,o,a,b}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Dynamics.FiniteCausalPortGraph.MatchedFiniteInstrument.common_normalized_compression_iff.__information_unit
  realizationName := ``choiEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{i,o,a,b,i',o'}⟩
  objectArena := .source ⟨arena.{i,o,a,b,i',o'}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{i,o,a,b,i',o'} ⟨choiEvidence.{i,o,a,b,i',o'}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize choiSignature (fun _ ⟨_, _, _, _, fi, _, fa, _, da, J, U, V⟩ c =>
    letI := fi
    letI := fa
    letI := da
    (krausMap(fun m => (V c)ᴴ * J.kraus c m * U)).choi_matrix) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.FiniteCausalPortGraph.MatchedFiniteInstrument
    definition := none
    coordinates := #[0, 1, 2, 3, 10, 11, 12]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 31
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms common_normalized_compression_iff
#print axioms choiEvidence
#print axioms choiAudit

end
end Reg.D5.S3.Quantum.Dynamics.FiniteCausalPortGraph.MatchedFiniteInstrument
