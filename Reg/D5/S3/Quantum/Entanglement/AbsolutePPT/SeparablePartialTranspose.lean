import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Entanglement.AbsolutePPT.SeparablePartialTranspose
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the second-factor partial transpose on the separable cone. -/

namespace Reg.D5.S3.Quantum.Entanglement.AbsolutePPT.SeparablePartialTranspose

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)
open _root_.D5.S3.Quantum.Entanglement.AbsolutePPT.SeparablePartialTranspose
open _root_.D5.S3.Resource.CompositeCones (separableCone)
open Matrix
open scoped ComplexOrder

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _m : ℕ, ℕ)
    (fun p => Matrix (Fin p.1 × Fin p.2) (Fin p.1 × Fin p.2) ℂ)
    (fun p => Matrix (Fin p.1 × Fin p.2) (Fin p.1 × Fin p.2) ℂ)

def actual : Realization signature :=
  realize signature (fun _ _ W => partialTranspose W) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -(1 : Matrix _ _ ℂ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ {m n : ℕ} {W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ},
    separableCone W → (O.readout () ⟨m, n⟩ W).PosSemidef

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz : separableCone (0 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) := by
    refine ⟨0, fun _ => 0, fun _ => 0, fun i => Fin.elim0 i, ?_⟩
    simp
  have hh := h (m := 1) (n := 1) hz
  have hd := hh.diag_nonneg (i := (0, 0))
  change (0 : ℂ) ≤ -1 at hd
  norm_num at hd

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨1, 1⟩, 0, 1, ?_⟩
  intro h
  have he := congrArg
    (fun T : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ => T (0, 0) (0, 0)) h
  change (0 : ℂ) = 1 at he
  exact zero_ne_one he

def registration : Registration arena (type_of% @separableCone_partialTranspose_posSemidef) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@separableCone_partialTranspose_posSemidef, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_dependence

def separablePartialTransposeRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@separableCone_partialTranspose_posSemidef) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Entanglement.AbsolutePPT.SeparablePartialTranspose.separableCone_partialTranspose_posSemidef.__information_unit,
  realizationName := `Reg.D5.S3.Quantum.Entanglement.AbsolutePPT.SeparablePartialTranspose.registration,
  realizationSource := none,
  generated := false,
  arena := .source ⟨arena⟩,
  objectArena := .source ⟨arena⟩,
  catalog := Lean.Name.anonymous,
  localNames := false,
  realization := .source arena ⟨registration⟩,
  correspondence := { stage := .evidence, objectStage := .evidence },
  bundleNonempty := .absent,
  readout := some (realize signature (fun _ _ W => partialTranspose W) (fun e => nomatch e)),
  variation := .absent,
  sensitivity := .absent,
  partialSensitivity := none,
  escapeFrom := none,
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.AbsolutePPT.SeparablePartialTranspose,
    definition := none,
    coordinates := #[0, 1],
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"],
      stateBinder := 2, functionOperand := false,
      stateOperand := none, booleanPredicate := false }] },
  continuation := .unknown,
  familyRecord := none,
  options := #[] }

end

end Reg.D5.S3.Quantum.Entanglement.AbsolutePPT.SeparablePartialTranspose
