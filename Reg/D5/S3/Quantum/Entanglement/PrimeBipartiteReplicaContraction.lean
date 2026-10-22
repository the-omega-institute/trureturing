import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Entanglement.PrimeBipartiteReplicaContraction
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.Entanglement.PrimeBipartiteReplicaContraction

open _root_.D5.S3.Quantum.Entanglement.PrimeBipartiteReplica
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Classical

universe u v

/-- Observe the source complex inverse at its exact rank-power operand. -/
abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℂ)

def actual : Realization signature :=
  realize signature (fun _ _ z => z⁻¹) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

/-- The full original telescope remains; no dictionary is a varying coordinate. -/
def arena : Arena where
  signature := signature
  Law r := ∀ {L : Type u} {R : Type v} [Fintype L] [Fintype R]
    {p n k : ℕ} [Fact p.Prime] [NeZero n]
    (A : Matrix L R (ZMod p)) (c : L ⊕ R → Fin k),
      sourceZ p n k c (graphState A) =
        r.readout () () ((p : ℂ) ^ (replicaMatrix n k A c).rank)

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  let A : Matrix (ULift.{u} Unit) (ULift.{v} Unit) (ZMod 2) := 0
  let c : ULift.{u} Unit ⊕ ULift.{v} Unit → Fin 2 :=
    Sum.elim (fun _ => 0) (fun _ => 1)
  have ht := h (p := 2) (n := 2) (k := 2) A c
  change sourceZ 2 2 2 c (graphState A) = 0 at ht
  have hm : replicaMatrix 2 2 A c = 0 := by
    ext i j
    simp [replicaMatrix, A]
  have hs := sourceZ_rank (n := 2) A c
  rw [hm, Matrix.rank_zero] at hs
  norm_num at hs
  rw [hs] at ht
  norm_num at ht

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℂ)⁻¹ ≠ (1 : ℂ)⁻¹
  norm_num

def rank_family : Registration arena.{u,v}
    (type_of% @sourceZ_rank.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sourceZ_rank.{u,v}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def rank_registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sourceZ_rank.{u,v}) (Realization signature) Type Unit := {
  unitName := `Reg.D5.S3.Quantum.Entanglement.PrimeBipartiteReplicaContraction.rank_unit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.PrimeBipartiteReplicaContraction.rank_family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨rank_family.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => z⁻¹) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.PrimeBipartiteReplicaContraction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.Entanglement.PrimeBipartiteReplicaContraction
