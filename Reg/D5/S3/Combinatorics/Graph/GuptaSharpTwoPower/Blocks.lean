import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.Blocks
import Reg.Support.UniverseSingleReadout

/-! The input matrix entry reconstructed by the supported Fourier inverse. -/

namespace Reg.D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.Blocks

open _root_.D5.S3.Combinatorics.Graph.GuptaSharpTwoPower
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

noncomputable section

abbrev Parameters := Σ N : ℕ, Σ x : ZMod N, ZMod N

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Parameters
    (fun p => Matrix (ZMod p.1) (ZMod p.1) ℚ) (fun _ => ℂ)

def actual : Realization signature :=
  realize signature (fun _ p A => (A p.2.1 p.2.2 : ℂ)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {N : ℕ} [NeZero N]
    (A : Matrix (ZMod N) (ZMod N) ℚ) (τ : ZMod N → ZMod N)
    (_ : ∀ i j, fourierMatrix A i j ≠ 0 → i = τ j) (x y : ZMod N),
    R.readout () ⟨N, x, y⟩ A = (N : ℂ)⁻¹ * ∑ j : ZMod N,
      fourierMatrix A (τ j) j * ZMod.stdAddChar (τ j * x - j * y)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let A : Matrix (ZMod 1) (ZMod 1) ℚ := fun _ _ => 1
  have hsupp (i j : ZMod 1) (_ : fourierMatrix A i j ≠ 0) : i = id j :=
    Subsingleton.elim _ _
  have he := (inverse_from_support A id hsupp 0 0).trans (h A id hsupp 0 0).symm
  simp [A, rejected, realize] at he

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 0, 0⟩, fun _ _ => 1, fun _ _ => 0, ?_⟩
  simp [actual, realize]

def family : Registration arena (type_of% @inverse_from_support) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@inverse_from_support, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@inverse_from_support) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.inverse_from_support.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.Blocks.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p A => (A p.2.1 p.2.2 : ℂ))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.Blocks
    definition := none
    coordinates := #[0, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "fn", "fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.Blocks
