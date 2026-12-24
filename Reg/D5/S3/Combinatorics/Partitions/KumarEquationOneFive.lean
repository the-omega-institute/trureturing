import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Partitions.KumarEquationOneFive

/-! Observe the area of the input in Kumar's weighted equivalence. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Partitions.KumarEquationOneFive

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Partitions.FerrersRowCoordinates (Rows)
open _root_.D5.S3.Combinatorics.Partitions.KumarEquationOneFive
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators

def signature : Signature where
  Params := Σ _ : ℕ, ℕ
  State p := Rows (p.1 - p.2) p.2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def arena : Arena where
  signature := signature
  Law r := ∀ {n k p : ℕ} (hk : k ≤ n) (_hp : Nat.Prime p),
    ∃ e : Rows (n - k) k ≃ PrintedDecorated hk,
      (∀ B, r.readout () ⟨n, k⟩ B = printedWeight (e B)) ∧
      (letI := printedFintype hk
       paperBinomial (p : ℚ) n k = ∑ part : PrintedPartition n k,
         (part.val.zipWith (fun c d =>
           (p : ℚ) ^ ((k + 1 - c) * d) * paperBinomial (p : ℚ) (k + 1 - d) (k + 1 - c))
           (part.val.tail ++ [0])).prod)

private def emptyDiagram : Rows 1 1 :=
  ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

private def oneBox : Rows 1 1 :=
  ⟨fun _ => 1, fun _ _ _ => le_rfl⟩

private theorem area_emptyDiagram : area emptyDiagram = 0 := by
  simp [area, emptyDiagram]

private theorem area_oneBox : area oneBox = 1 := by
  simp [area, oneBox]

private def erased : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℕ)) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have hk : 1 ≤ 2 := by decide
  have hp : Nat.Prime 2 := Nat.prime_two
  obtain ⟨actualEquiv, actualWeight, _⟩ := result hk hp
  obtain ⟨candidate, candidateWeight, _⟩ := law (n := 2) (k := 1) (p := 2) hk hp
  obtain ⟨B, hB⟩ := candidate.surjective (actualEquiv oneBox)
  have hzero : 0 = printedWeight (candidate B) := candidateWeight B
  rw [hB, ← actualWeight oneBox, area_oneBox] at hzero
  exact Nat.zero_ne_one hzero

noncomputable def familyRegistration : Registration arena (type_of% (@result)) where
  actual := realize signature (fun _ _ B => area B) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@result, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j hj
      exact (hj (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨2, 1⟩, emptyDiagram, oneBox, ?_⟩
    change area emptyDiagram ≠ area oneBox
    rw [area_emptyDiagram, area_oneBox]
    exact Nat.zero_ne_one

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@result) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Partitions.KumarEquationOneFive.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Partitions.KumarEquationOneFive.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => area B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Partitions.KumarEquationOneFive
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Partitions.KumarEquationOneFive
