import D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargestCoordinateBound
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargestCoordinateBound

open _root_.D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargestCoordinateBound
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
noncomputable section

abbrev Coordinates := Σ n : ℕ, Fin n → ℕ

abbrev signature := Reg.Support.SingleDependentReadout.signature Coordinates
  (fun p => Fin p.1) (fun _ => ℚ)

def actual : Realization signature :=
  realize signature (fun _ p i => (p.2 i : ℚ)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 43) (fun e => nomatch e)

/-- Substitute the readout at the final index, preserving the theorem's full telescope. -/
def arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (hn : 4 ≤ n) (X : Fin n → ℕ)
    (hpos : ∀ i, 0 < X i) (hmono : Monotone X) (m : ℕ)
    (h₃ : m = MvPolynomial.eval X (MvPolynomial.esymm (Fin n) ℕ 3))
    (hnth : m = MvPolynomial.eval X (MvPolynomial.esymm (Fin n) ℕ n)),
    R.readout () ⟨n, X⟩ ⟨n - 1, by change n - 1 < n; omega⟩ ≤
      1 / 12 * (27 * (n : ℚ) ^ 4 - 190 * (n : ℚ) ^ 3 + 471 * (n : ℚ) ^ 2
        - 500 * (n : ℚ) + 216)

private def solution : Fin 4 → ℕ := ![2, 3, 7, 42]

private theorem solution_sigma (j : ℕ) :
    MvPolynomial.eval solution (MvPolynomial.esymm (Fin 4) ℕ j) =
      (([2, 3, 7, 42] : List ℕ) : Multiset ℕ).esymm j := by
  have hvalues : Finset.univ.val.map solution = (([2, 3, 7, 42] : List ℕ) : Multiset ℕ) := by
    rw [Fin.univ_val_map]
    rfl
  rw [← hvalues]
  simpa [MvPolynomial.aeval_def] using
    (MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin 4) ℕ j solution)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have h₃ : 1764 = MvPolynomial.eval solution (MvPolynomial.esymm (Fin 4) ℕ 3) := by
    rw [solution_sigma]
    decide
  have h₄ : 1764 = MvPolynomial.eval solution (MvPolynomial.esymm (Fin 4) ℕ 4) := by
    rw [solution_sigma]
    decide
  have bound := h 4 (by decide) solution
    (by decide) (by intro i j hij; revert hij; fin_cases i <;> fin_cases j <;> decide)
    1764 h₃ h₄
  change (43 : ℚ) ≤ 1 / 12 * (27 * 4 ^ 4 - 190 * 4 ^ 3 + 471 * 4 ^ 2 - 500 * 4 + 216) at bound
  norm_num at bound

def family : Registration arena (type_of% (@largest_coordinate_le)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨largest_coordinate_le, rejected, rejected_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := by
    intro role
    cases role
    refine ⟨⟨4, solution⟩, (0 : Fin 4), (3 : Fin 4), ?_⟩
    change (2 : ℚ) ≠ 42
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@largest_coordinate_le) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargestCoordinateBound.largest_coordinate_le.__information_unit
  realizationName := `Reg.D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargestCoordinateBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p i => (p.2 i : ℚ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargestCoordinateBound
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargestCoordinateBound
