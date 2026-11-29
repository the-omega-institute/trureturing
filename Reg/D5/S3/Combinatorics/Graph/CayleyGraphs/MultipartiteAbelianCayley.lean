import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Graph.CayleyGraphs.MultipartiteAbelianCayley

/-! Source registration for the attained maximum in the universal host bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.MultipartiteAbelianCayley

open _root_.D5.S3.Combinatorics.Graph.CayleyGraphs.MultipartiteAbelianCayley
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open SimpleGraph

universe u

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun k => Fin k → ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ a => maxPartSize a) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

/-- The observation is the largest part in the universal lower bound. -/
abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} (a : Fin k → ℕ), 0 < k → (∀ i, 0 < a i) →
    Nat.card (ZMod (k * maxPartSize a)) = k * maxPartSize a ∧
    (∃ S : Set (ZMod (k * maxPartSize a)), 0 ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧
      Nonempty (completeMultipartiteGraph (fun i => Fin (a i)) ↪g addCayley S)) ∧
    (∀ (A : Type u) [Fintype A] [AddCommGroup A] (S : Set A),
      0 ∉ S → (∀ s ∈ S, -s ∈ S) →
      (completeMultipartiteGraph (fun i => Fin (a i)) ↪g addCayley S) →
      k * R.readout () k a ≤ Fintype.card A)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let f : completeMultipartiteGraph (fun _ : Fin 1 => Fin 1) ↪g
      addCayley (∅ : Set (ULift.{u} (ZMod 1))) :=
    ⟨⟨fun _ => 0, by
      rintro ⟨i, r⟩ ⟨j, s⟩ _
      have hij : i = j := Subsingleton.elim _ _
      subst j
      rw [show r = s from Subsingleton.elim _ _]⟩, by
      intro x y
      change (addCayley (∅ : Set (ULift.{u} (ZMod 1)))).Adj 0 0 ↔ x.1 ≠ y.1
      simp [Subsingleton.elim x.1 y.1]⟩
  have hb := (h (fun _ : Fin 1 => 1) (by decide) (fun _ => by decide)).2.2
    (ULift.{u} (ZMod 1)) ∅ (by simp) (by simp) f
  have hcard : Fintype.card (ULift.{u} (ZMod 1)) = 1 := by simp
  rw [hcard] at hb
  exact (by decide : ¬ 1 * 2 ≤ 1) hb

def source_registration : Registration arena.{u} (type_of% (@result.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.{u}.Law actual rejected
    rejected_law
  dependence := by
    rintro ⟨⟩
    exact ⟨1, (fun _ => 1), (fun _ => 2), by decide⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@result.{u}) (Realization signature) Unit Unit := {
  unitName := Lean.Name.str
    `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.MultipartiteAbelianCayley "unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.MultipartiteAbelianCayley.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ a => maxPartSize a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyGraphs.MultipartiteAbelianCayley
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg",
        "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.MultipartiteAbelianCayley
