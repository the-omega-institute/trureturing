import D5.S3.LinearAlgebra.Matrix.CoordinateProjectionOverlap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.LinearAlgebra.Matrix.CoordinateProjectionOverlap

open _root_.CoordinateProjection PairedRadixAddresses _root_.Matrix LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

namespace Overlap

abbrev Context :=
  Σ ι : Type, Σ K : Type, Σ _ : Fintype ι, Σ _ : DecidableEq ι, Field K

abbrev signature : Signature where
  Params := Context
  State c := Finset c.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Nat
  Anchor := Empty
  finiteAnchor := inferInstance

private def observedRank (c : Context) (s : Finset c.1) : Nat :=
  letI : Fintype c.1 := c.2.2.1
  letI : DecidableEq c.1 := c.2.2.2.1
  letI : Field c.2.1 := c.2.2.2.2
  (project (K := c.2.1) s).rank

def actual : Realization signature :=
  realize signature (fun _ => observedRank) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ι K : Type} [f : Fintype ι] [eq : DecidableEq ι] [k : Field K]
    (s t : Finset ι),
    let A := project (K := K) s
    let B := project (K := K) t
    R.readout () ⟨ι, K, f, eq, k⟩ s = s.card ∧ B.rank = t.card ∧
      A * B = project (s ∩ t) ∧ B * A = project (s ∩ t) ∧
      (A * B).rank = (s ∩ t).card

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := (@h (Fin 1) ℚ _ _ _ {0} ∅).1
  change (0 : Nat) = 1 at bad
  omega

def family : Registration arena (type_of% (@overlap)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@overlap, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨erased, fun j h => (h (Subsingleton.elim _ _)).elim, rfl, erased_fails⟩
    · intro i
      exact nomatch i
  dependence := by
    intro i
    refine ⟨⟨Fin 1, ℚ, inferInstance, inferInstance, inferInstance⟩, ∅, {0}, ?_⟩
    change (project (K := ℚ) (∅ : Finset (Fin 1))).rank ≠ (project (K := ℚ) {0}).rank
    rw [(overlap (K := ℚ) (∅ : Finset (Fin 1)) {0}).1,
      (overlap (K := ℚ) (∅ : Finset (Fin 1)) {0}).2.1]
    decide

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@overlap) (Realization signature) Unit Unit where
  unitName := `CoordinateProjection.overlap.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.CoordinateProjectionOverlap.Overlap.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => observedRank) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CoordinateProjectionOverlap
    definition := none
    -- The source scope captures the rank readout's instance dependencies.
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Overlap

namespace Addressed

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => Fin 64) (fun _ => Fin 64)

def actual : Realization signature :=
  realize signature (fun _ _ i => i) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 42) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (f : Word 4 → Fin 64) (_hf : f = blockAddress ∨ f = mortonAddress) (K : Type) [Field K],
    let D := project (K := K) (diagonalWords.image f)
    let P := fun i : Fin 64 => project (K := K) {i}
    D.rank = 8 ∧ (P 42).rank = 1 ∧ P 42 * D = 0 ∧ D * P 42 = 0 ∧
      (0 : Fin 64) ∈ diagonalWords.image f ∧
      (∀ i ∈ diagonalWords.image f, (P i).rank = 1 ∧
        P (R.readout () () i) * D = P i ∧ D * P i = P i) ∧
      (∀ (v : Fin 64 → K) (w : Word 4), (D *ᵥ v) (f w) = dephase (v ∘ f) w)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have altered := h blockAddress (Or.inl rfl) ℚ
  have original := addressedProjection blockAddress (Or.inl rfl) ℚ
  have h0 := altered.2.2.2.2.2.1 0 altered.2.2.2.2.1
  have hone := (original.2.2.2.2.2.1 0 original.2.2.2.2.1).1
  have hzero := original.2.2.1
  have hz : project (K := ℚ) ({0} : Finset (Fin 64)) = 0 :=
    h0.2.1.symm.trans hzero
  change (project (K := ℚ) ({0} : Finset (Fin 64))).rank = 1 at hone
  rw [hz, Matrix.rank_zero] at hone
  omega

def family : Registration arena (type_of% addressedProjection) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨addressedProjection, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change (0 : Fin 64) ≠ 1
    decide

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    addressedProjection (Realization signature) Unit Unit where
  unitName := `CoordinateProjection.addressedProjection.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.CoordinateProjectionOverlap.Addressed.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ i => i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CoordinateProjectionOverlap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "arg", "arg",
        "arg", "fn", "arg", "body", "body", "arg", "fn", "arg", "fn", "arg", "fn", "arg", "arg"]
      -- The four outer binders and the two projector lets precede i.
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Addressed

end

end Reg.D5.S3.LinearAlgebra.Matrix.CoordinateProjectionOverlap
