import D5.S3.VertexAlgebra.StateField.C48VacuumWordTrace
import Reg.D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction
import Reg.Support.UniverseSingleReadout

/-! Source-bound equality readout for the vacuum-word zero-mode action. -/

namespace Reg.D5.S3.VertexAlgebra.StateField.C48VacuumWordTrace

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.VertexAlgebra.LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open _root_.D5.S3.VertexAlgebra.StateField.BorcherdsPermutations (modesOfStateField)
open _root_.D5.S3.VertexAlgebra.StateField.C48VacuumWard
open _root_.Reg.D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction (zeroVertexAlgebra)
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false
noncomputable section
universe u

private abbrev wordSignature := signature (Type u) id (fun V => V → Prop)

private def equalityReadout : Realization wordSignature.{u} :=
  realize _ (fun _ _ x y => x = y) (fun e => nomatch e)

private def disequalityReadout : Realization wordSignature.{u} :=
  realize _ (fun _ _ x y => x ≠ y) (fun e => nomatch e)

private abbrev wordArena : Arena where
  signature := wordSignature.{u}
  Law R := ∀ {V : Type u} [AddCommGroup V] [Module ℂ V]
    {F : StateFieldVertexAlgebra V} {ω x : V} {p : ℂ},
    let μ := modesOfStateField F.stateField
    ∀ (_vir : ∀ (m n : ℤ) (y : V),
      μ (m + 1) ω (μ (n + 1) ω y) =
        μ (n + 1) ω (μ (m + 1) ω y) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω y + (central m n : ℂ) • y)
    (_translate : F.translation = μ 0 ω)
    (_highest : ∀ m > (0 : ℤ), μ (m + 1) ω x = 0)
    (_weight : μ 1 ω x = p • x)
    (rs : List ℤ) (_valid : ∀ r ∈ rs, 1 < r),
    R.readout () V (μ (rs.sum - 1) (vacuumWord F ω rs) x) (primaryEigenvalueAt p rs • x)

private theorem disequality_rejected : ¬ wordArena.{u}.Law disequalityReadout := by
  intro law
  exact law (F := zeroVertexAlgebra) (ω := 0) (x := 0) (p := 0)
    (fun _ _ _ => Subsingleton.elim _ _) (Subsingleton.elim _ _)
    (fun _ _ => Subsingleton.elim _ _) (Subsingleton.elim _ _) [] (by simp)
    (@Subsingleton.elim _ (inferInstanceAs (Subsingleton (ULift.{u} (Fin 0) → ℂ))) _ _)

def zeroModeSource : Registration wordArena.{u}
    (type_of% @vacuumWord_zero_mode_on_primary_at.{u}) where
  actual := equalityReadout
  bridge := Iff.rfl
  variation := ⟨@vacuumWord_zero_mode_on_primary_at, disequalityReadout, disequality_rejected⟩
  sensitivity := sensitivity _ _ _ disequality_rejected
  dependence := by
    intro _
    refine ⟨ULift.{u} ℂ, ⟨0⟩, ⟨1⟩, ?_⟩
    intro h
    have h' : (ULift.up (1 : ℂ) : ULift.{u} ℂ) = ULift.up 0 :=
      Eq.mp (congrFun h (ULift.up 0)) rfl
    exact one_ne_zero (congrArg ULift.down h')

def zeroModeRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@vacuumWord_zero_mode_on_primary_at.{u}) (Realization wordSignature.{u}) Unit Unit where
  unitName :=
    `D5.S3.VertexAlgebra.StateField.C48VacuumWard.vacuumWord_zero_mode_on_primary_at.__information_unit
  realizationName := `Reg.D5.S3.VertexAlgebra.StateField.C48VacuumWordTrace.zeroModeSource
  realizationSource := none
  arena := .source ⟨wordArena⟩
  objectArena := .source ⟨wordArena⟩
  catalog := Lean.Name.anonymous
  generated := false
  localNames := false
  realization := .source wordArena ⟨zeroModeSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize wordSignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.StateField.C48VacuumWordTrace
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.VertexAlgebra.StateField.C48VacuumWordTrace
