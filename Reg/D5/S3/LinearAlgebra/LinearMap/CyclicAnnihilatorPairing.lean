import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.LinearAlgebra.LinearMap.CyclicAnnihilatorPairing
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.PUnit
import Mathlib.Algebra.Module.ULift
import Mathlib.Data.Rat.Defs

/-! A dependent scalar readout for the cyclic annihilator pairing criterion. -/

namespace Reg.D5.S3.LinearAlgebra.LinearMap.CyclicAnnihilatorPairing

open LeanInformationAudit
open _root_.D5.S3.LinearAlgebra.LinearMap.CyclicAnnihilatorPairing
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.UniverseSingleReadout (signature sensitivity)

noncomputable section
universe u v w

abbrev Params := Type u
abbrev sig := signature Params.{u} (fun K => K) (fun K => K)

def actual : Realization sig.{u} := realize sig (fun _ _ x => x) (fun e => nomatch e)
def stuck : Realization sig.{u} := by
  classical
  exact realize sig (fun _ K x =>
    if h : K = ULift.{u} ℚ then h.symm ▸ (0 : ULift.{u} ℚ) else x)
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law ρ := ∀ {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {W : Type w} [AddCommGroup W] [Module K W] [FiniteDimensional K V]
    (Γ : V →ₗ[K] Module.End K W) (κ : V → V → K) (q : K)
    (hc : ∀ a b z, Γ a (Γ b z) + q • Γ b (Γ a z) = κ a b • z)
    (hκ : ∀ a, (∀ b, κ a b = 0) → a = 0)
    (A B : Submodule K V) (r : W) (ℓ : W →ₗ[K] K) (hℓ : ℓ ≠ 0)
    (hA : ∀ a ∈ A, ∀ z, ℓ (Γ a z) = 0) (hB : ∀ b ∈ B, Γ b r = 0)
    (hcyc : Submodule.span K (Set.range (wordVector Γ r)) = ⊤),
    IsCompl A B ↔ ρ.readout () K (ℓ r) ≠ 0 ∧
      Module.finrank K A + Module.finrank K B = Module.finrank K V

private theorem stuck_law : ¬ arena.{u,v,w}.Law stuck := by
  intro law
  let K := ULift.{u} ℚ
  let V := PUnit.{v + 1}
  let W := ULift.{w} ℚ
  let ℓ : W →ₗ[K] K :=
    { toFun := fun z => ULift.up z.down
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let r : W := ULift.up 1
  have hℓ : ℓ ≠ 0 := by
    intro h
    have he := LinearMap.congr_fun h r
    change (1 : K) = 0 at he
    exact one_ne_zero he
  have hcyc : Submodule.span K
      (Set.range (wordVector (0 : V →ₗ[K] Module.End K W) r)) = ⊤ := by
    apply top_unique
    intro z _
    have hr : r ∈ Submodule.span K
        (Set.range (wordVector (0 : V →ₗ[K] Module.End K W) r)) :=
      Submodule.subset_span ⟨[], rfl⟩
    have hz := (Submodule.span K
      (Set.range (wordVector (0 : V →ₗ[K] Module.End K W) r))).smul_mem
        (ULift.up z.down : K) hr
    have he : (ULift.up z.down : K) • r = z := by
      apply ULift.ext
      change z.down * 1 = z.down
      exact mul_one _
    exact he ▸ hz
  have hcomp : IsCompl (⊥ : Submodule K V) ⊥ := by
    refine ⟨disjoint_bot_left, ?_⟩
    apply codisjoint_iff.mpr
    exact Subsingleton.elim _ _
  have h := (law (0 : V →ₗ[K] Module.End K W) (fun _ _ => 0) 0
    (by intros; simp) (by intros; exact Subsingleton.elim _ _)
    ⊥ ⊥ r ℓ hℓ (by intros; simp) (by intros; simp) hcyc).mp hcomp
  exact h.1 (by simp [stuck, realize, K])

def source_registration : Registration arena.{u,v,w}
    (type_of% (@annihilator_complement_iff.{u,v,w})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@annihilator_complement_iff.{u,v,w}, stuck, stuck_law⟩
  sensitivity := sensitivity _ actual stuck stuck_law
  dependence := by
    intro _
    refine ⟨ULift.{u} ℚ, 0, 1, ?_⟩
    exact zero_ne_one

def annihilator_complement_iff_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@annihilator_complement_iff.{u,v,w}) (Realization sig.{u}) Type Unit where
  unitName := `D5.S3.LinearAlgebra.LinearMap.CyclicAnnihilatorPairing.annihilator_complement_iff.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.LinearMap.CyclicAnnihilatorPairing.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨source_registration.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.LinearMap.CyclicAnnihilatorPairing
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #[]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.LinearAlgebra.LinearMap.CyclicAnnihilatorPairing
