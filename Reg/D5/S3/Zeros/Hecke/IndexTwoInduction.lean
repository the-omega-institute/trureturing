import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Zeros.Hecke.IndexTwoInduction
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Data.ZMod.Basic

/-! Source-family registration for the actual induced coset polynomial. -/

namespace Reg.D5.S3.Zeros.Hecke.IndexTwoInduction

open _root_.D5.S3.Zeros.Hecke.IndexTwoInduction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
universe u v

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ k : Type u, CommRing k)
    (fun p => letI : CommRing p.1 := p.2; Polynomial p.1)
    (fun p => letI : CommRing p.1 := p.2; Polynomial p.1 → Prop)

def actual : Realization signature.{u} :=
  realize signature (fun _ _ p q => p = q) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {k : Type u} {G : Type v} [Group G] {H : Subgroup G} [ring : CommRing k]
    (hH : H.index = 2) (c : G) (hc : c ∉ H) (χ : H →* kˣ),
    let e := inducedCoordinates hH c hc χ
    letI := Module.Free.of_equiv e.symm
    letI := Module.Finite.equiv e.symm
    R.readout () ⟨k, ring⟩
      ((Representation.ind H.subtype (scalarCharacter χ)) c).charpoly
      (Polynomial.X ^ 2 - Polynomial.C (χ ⟨c ^ 2, H.sq_mem_of_index_two hH c⟩ : k))

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  exact h (k := ULift.{u} ℚ) (G := ULift.{v} (Multiplicative (ZMod 2)))
    (H := ⊥) (by simp [Subgroup.index_bot])
    (ULift.up (Multiplicative.ofAdd 1)) (by
      intro hm
      have he := Subgroup.mem_bot.mp hm
      have hd := congrArg (fun x : ULift.{v} (Multiplicative (ZMod 2)) => x.down) he
      have hz : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd hd
      exact (by decide : (1 : ZMod 2) ≠ 0) hz) 1

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  refine ⟨⟨ULift.{u} ℚ, inferInstance⟩,
    (0 : Polynomial (ULift.{u} ℚ)), (1 : Polynomial (ULift.{u} ℚ)), ?_⟩
  intro he
  have hf : (1 : Polynomial (ULift.{u} ℚ)) = 0 := Eq.mp (congrFun he 0) rfl
  exact one_ne_zero hf

def source_registration : Registration arena.{u,v}
    (type_of% (@induced_coset_charpoly.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@induced_coset_charpoly.{u,v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@induced_coset_charpoly.{u,v}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Zeros.Hecke.IndexTwoInduction.unit
  realizationName := `Reg.D5.S3.Zeros.Hecke.IndexTwoInduction.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source_registration.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ p q => p = q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.Hecke.IndexTwoInduction
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source_registration
#print axioms registration

end
end Reg.D5.S3.Zeros.Hecke.IndexTwoInduction
