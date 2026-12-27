import D5.S3.Arith.Lattices.PadicTree.LatticeTree
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observations of the bound defining the content and of the distance between lattice classes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.Lattices.PadicTree.LatticeTree

open Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Arith.Lattices.PadicTree.LatticeTree

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

namespace IsLeastMatContent

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (ℕ) (fun _ => ℤ) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ p c => (p : ℝ) ^ (-c)) (fun e => nomatch e)

/-- The bound on the entries is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {p : ℕ} [Fact p.Prime] {M : Matrix (Fin 2) (Fin 2) ℚ_[p]} (_ : M ≠ 0),
    IsLeast {v : ℤ | ∃ i j, M i j ≠ 0 ∧ (M i j).valuation = v} (matContent M) ∧
      ∀ c : ℤ, c ≤ matContent M ↔ ∀ i j, ‖M i j‖ ≤ F.readout () p c

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h := ((law (p := 3) (M := 1) one_ne_zero).2 _).1 le_rfl 0 0
  have h' : ‖(1 : Matrix (Fin 2) (Fin 2) ℚ_[3]) 0 0‖ ≤ 0 := h
  norm_num at h'

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨2, 0, 1, fun h => ?_⟩
  have h' : ((2 : ℕ) : ℝ) ^ (-0 : ℤ) = ((2 : ℕ) : ℝ) ^ (-1 : ℤ) := h
  norm_num at h'

noncomputable def source : Registration arena (type_of% @isLeast_matContent) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isLeast_matContent, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isLeast_matContent)
    (Realization signature) Unit Unit where
  unitName := .str ``isLeast_matContent "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p c => (p : ℝ) ^ (-c)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Lattices.PadicTree.LatticeTree
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IsLeastMatContent

namespace IsTreeLatticeGraph

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Unit) (fun _ => ℕ) (fun _ => ℤ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ d => (d : ℤ)) (fun e => nomatch e)

/-- All lattice classes are declared to coincide: every distance is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ (p : ℕ) [Fact p.Prime],
    (latticeGraph p).IsTree ∧
    (∀ v : LatticeVertex p, ∃ M : Matrix (Fin 2) (Fin 2) ℚ_[p], M.det ≠ 0 ∧ vertexOf M = v) ∧
    (∀ M N : Matrix (Fin 2) (Fin 2) ℚ_[p], M.det ≠ 0 → N.det ≠ 0 →
      F.readout () () ((latticeGraph p).dist (vertexOf M) (vertexOf N)) =
        (N * M⁻¹).det.valuation - 2 * matContent (N * M⁻¹)) ∧
    ∀ N : GL (Fin 2) ℚ_[p],
      (∀ M : Matrix (Fin 2) (Fin 2) ℚ_[p], M.det ≠ 0 →
        translate N (vertexOf M) = vertexOf (M * N.1)) ∧
      (∀ (M : GL (Fin 2) ℚ_[p]) (v : LatticeVertex p),
        translate N (translate M v) = translate (M * N) v) ∧
      ∀ v w : LatticeVertex p,
        (latticeGraph p).dist (translate N v) (translate N w) = (latticeGraph p).dist v w

/-- The lattice spanned by the rows `(1, 0)` and `(0, 3)`. -/
private noncomputable def diag : Matrix (Fin 2) (Fin 2) ℚ_[3] := !![1, 0; 0, 3]

private theorem det_diag : diag.det = ((3 : ℕ) : ℚ_[3]) := by
  rw [diag, Matrix.det_fin_two_of]
  norm_num

/-- The determinant `3` of `diag` has odd valuation, so its distance formula is odd. -/
private theorem formula_ne_zero :
    (diag * (1 : Matrix (Fin 2) (Fin 2) ℚ_[3])⁻¹).det.valuation -
      2 * matContent (diag * (1 : Matrix (Fin 2) (Fin 2) ℚ_[3])⁻¹) ≠ 0 := by
  rw [inv_one, mul_one, det_diag, Padic.valuation_p]
  omega

private theorem det_diag_ne : diag.det ≠ 0 := by
  rw [det_diag]
  norm_num

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  exact formula_ne_zero ((law 3).2.2.1 1 diag (by simp) det_diag_ne).symm

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨(), 0, 1, fun h => zero_ne_one (Nat.cast_injective (R := ℤ) h)⟩

noncomputable def source : Registration arena (type_of% @isTree_latticeGraph) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isTree_latticeGraph, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isTree_latticeGraph)
    (Realization signature) Unit Unit where
  unitName := .str ``isTree_latticeGraph "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ _ d => (d : ℤ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Lattices.PadicTree.LatticeTree
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "fn", "arg", "body", "body", "body", "body", "fn",
        "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IsTreeLatticeGraph

end Reg.D5.S3.Arith.Lattices.PadicTree.LatticeTree
