import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.FiniteGroups.SubdirectProducts.DoubleDerivedPair
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.ZMod.Basic

/-! The supported-product readout on the complete family of ambient groups. -/

set_option autoImplicit false

namespace Reg.D5.S3.FiniteGroups.SubdirectProducts.DoubleDerivedPair

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.FiniteGroups.SubdirectProducts.DoubleDerivedPair

universe u

abbrev signature : Signature where
  Params := Σ A : Type u, Group A
  State p := letI := p.2; Subgroup p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := letI := p.2; Subgroup (p.1 × p.1)
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} := realize signature
  (fun _ p B => letI := p.2; B.prod B) Empty.elim

def rejected : Realization signature.{u} := realize signature
  (fun _ p _ => letI := p.2; ⊤) Empty.elim

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {A : Type u} [Group A] (K : Subgroup (A × A)) (B : Subgroup A)
    (_ : K.map (MonoidHom.fst A A) = ⊤)
    (_ : K.map (MonoidHom.snd A A) = ⊤)
    (_ : ⁅commutator A, commutator A⁆ = B)
    (_ : ⁅B, commutator A⁆ = B),
    ⁅⁅K, K⁆, ⁅K, K⁆⁆ = R.readout () ⟨A, inferInstance⟩ B ↔ B.prod B ≤ K

private abbrev Sample := ULift.{u} (Multiplicative (ZMod 2))

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hfst : (⊤ : Subgroup (Sample.{u} × Sample.{u})).map
      (MonoidHom.fst _ _) = ⊤ := by
    rw [Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr (fun x => ⟨(x, 1), rfl⟩)
  have hsnd : (⊤ : Subgroup (Sample.{u} × Sample.{u})).map
      (MonoidHom.snd _ _) = ⊤ := by
    rw [Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr (fun x => ⟨(1, x), rfl⟩)
  have hh := h (A := Sample.{u}) ⊤ ⊥ hfst hsnd
    (by simp [commutator_eq_bot]) (by simp)
  have he : (⊥ : Subgroup (Sample.{u} × Sample.{u})) = ⊤ := by
    simpa [rejected, realize, ← commutator_def, commutator_eq_bot] using hh.mpr le_top
  have hm : ((ULift.up (Multiplicative.ofAdd 1), 1) : Sample.{u} × Sample.{u}) ∈
      (⊥ : Subgroup (Sample.{u} × Sample.{u})) := he.symm ▸ Subgroup.mem_top _
  have hz := congrArg (fun x : Sample.{u} × Sample.{u} => Multiplicative.toAdd x.1.down)
    (Subgroup.mem_bot.mp hm)
  exact one_ne_zero (show (1 : ZMod 2) = 0 from hz)

def evidence : Registration arena.{u} (type_of% (@double_derived_eq_prod.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨double_derived_eq_prod, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e; exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨Sample.{u}, inferInstance⟩, ⊥, ⊤, ?_⟩
    intro he
    have hm : ((ULift.up (Multiplicative.ofAdd 1), 1) : Sample.{u} × Sample.{u}) ∈
        (⊥ : Subgroup Sample.{u}).prod ⊥ := by
      change _ ∈ actual.readout i ⟨Sample.{u}, inferInstance⟩ ⊥
      rw [he]
      exact ⟨Subgroup.mem_top _, Subgroup.mem_top _⟩
    have hz := congrArg (fun x : Sample.{u} => Multiplicative.toAdd x.down)
      (Subgroup.mem_bot.mp hm.1)
    exact one_ne_zero (show (1 : ZMod 2) = 0 from hz)

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@double_derived_eq_prod.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.FiniteGroups.SubdirectProducts.DoubleDerivedPair.double_derived_eq_prod.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.SubdirectProducts.DoubleDerivedPair.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p B => letI := p.2; B.prod B) Empty.elim)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.SubdirectProducts.DoubleDerivedPair
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.FiniteGroups.SubdirectProducts.DoubleDerivedPair
