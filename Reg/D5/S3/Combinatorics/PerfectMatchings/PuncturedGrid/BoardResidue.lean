import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid.BoardResidue
import Reg.Support.DependentFamily

/-! # The exact matching count as an observation of the punctured board -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid.BoardResidue

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.ByunBoardResidue _root_.ByunGridEncoding

noncomputable section

abbrev signature : Signature where
  Params := Σ _ : ℕ, ℕ
  State pq := FaceCell pq.1 pq.2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {p q : ℕ} (z : FaceCell p q),
    Int.ModEq 8 (r.readout () ⟨p, q⟩ z)
      (if Nat.gcd (p + 1) (q + 1) = 2 ∧ Odd (z.1.val + 1) ∧ Odd (z.2.val + 1) then
        2 * (-1 : ℤ) ^ ((p * q - 1) / 2) else 0)

def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def firstHole : FaceCell 1 3 := (0, 0)
private def secondHole : FaceCell 1 3 := (0, 1)

private theorem firstHole_branch :
    Nat.gcd (1 + 1) (3 + 1) = 2 ∧
      Odd (firstHole.1.val + 1) ∧ Odd (firstHole.2.val + 1) := by
  decide

private theorem firstHole_residue :
    Int.ModEq 8 (Nat.card {M : (boardGraph firstHole).Subgraph // M.IsPerfectMatching} : ℤ)
      (-2) := by
  have h := card_boardMatching_modEq_eight firstHole
  rw [ite_eq_left firstHole_branch] at h
  exact h

private theorem secondHole_residue :
    Int.ModEq 8
      (Nat.card {M : (boardGraph secondHole).Subgraph // M.IsPerfectMatching} : ℤ) 0 := by
  have hbranch : ¬ (Nat.gcd (1 + 1) (3 + 1) = 2 ∧
      Odd (secondHole.1.val + 1) ∧ Odd (secondHole.2.val + 1)) := by
    decide
  simpa only [ite_eq_right hbranch] using card_boardMatching_modEq_eight secondHole

private theorem negTwo_not_modEq_zero : ¬ Int.ModEq 8 (-2) 0 := by
  decide

private theorem zeroReadout_rejected : ¬ arena.Law zeroReadout := by
  intro h
  have hx : Int.ModEq 8 0 _ := h firstHole
  rw [ite_eq_left firstHole_branch] at hx
  exact negTwo_not_modEq_zero (show Int.ModEq 8 0 (-2) from hx).symm

def sourceRegistration :
    Registration arena (type_of% (@card_boardMatching_modEq_eight)) where
  actual := realize signature
    (fun _ _ z => (Nat.card {M : (boardGraph z).Subgraph // M.IsPerfectMatching} : ℤ))
    (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@card_boardMatching_modEq_eight, zeroReadout, zeroReadout_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨zeroReadout, ?_, rfl, zeroReadout_rejected⟩
      intro j hji
      exact (hji (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨1, 3⟩, firstHole, secondHole, ?_⟩
    intro heq
    change (Nat.card {M : (boardGraph firstHole).Subgraph // M.IsPerfectMatching} : ℤ) =
      (Nat.card {M : (boardGraph secondHole).Subgraph // M.IsPerfectMatching} : ℤ) at heq
    have hx := firstHole_residue
    rw [heq] at hx
    exact negTwo_not_modEq_zero (hx.symm.trans secondHole_residue)

def registration_1 :
    Contract.Registration.{_, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@card_boardMatching_modEq_eight) (Realization signature) Unit Unit := {
  unitName := Lean.Name.str (Lean.Name.str
    `ByunBoardResidue.card_boardMatching_modEq_eight
    "Reg.D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid.BoardResidue/Reg.D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid.BoardResidue.arena/[anonymous]")
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid.BoardResidue.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ z => (Nat.card {M : (boardGraph z).Subgraph // M.IsPerfectMatching} : ℤ))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid.BoardResidue
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `pp.unicode.fun, value := .bool true },
    { name := `relaxedAutoImplicit, value := .bool false }] }

end

end Reg.D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid.BoardResidue
