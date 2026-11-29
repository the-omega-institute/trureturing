import LeanInformationAuditInterface.Contract.Registration
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Reg.Support.DependentFamily
import D5.S3.Quantum.Algebra.IcosahedralRotors.BinaryIcosahedralD5

/-! Observations of the real embedding, Hurwitz conjugation, and generation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4096

namespace Reg.D5.S3.Quantum.Algebra.IcosahedralRotors.BinaryIcosahedralD5

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.IcosahedralRotors.BinaryIcosahedralD5

noncomputable section

private theorem one_readout_sensitive (A : Arena)
    (actual bad : Realization A.signature)
    (hrole : Subsingleton A.signature.Role) (hanchor : IsEmpty A.signature.Anchor)
    (hbad : ¬ A.Law bad) : Sensitivity A actual := by
  constructor
  · intro i
    exact ⟨bad, fun j hj => (hj (hrole.elim j i)).elim,
      funext (fun e => (hanchor.false e).elim), hbad⟩
  · intro e
    exact (hanchor.false e).elim

private abbrev quaternionSignature : Signature where
  Params := Unit
  State _ := BinaryIcosahedral
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Quaternion ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def quaternionActual : Realization quaternionSignature :=
  realize quaternionSignature (fun _ _ g => toQuaternion g) (fun e => nomatch e)

private def quaternionErased : Realization quaternionSignature :=
  realize quaternionSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev quaternionArena : Arena where
  signature := quaternionSignature
  Law F := Function.Injective toQuaternion ∧
    ∀ g : BinaryIcosahedral, Quaternion.normSq (doubled g) = 4 ∧
      Quaternion.normSq (F.readout () () g) = 1 ∧ doubled g⁻¹ = star (doubled g) ∧
      ∀ h : BinaryIcosahedral, doubled (g * h) + doubled (g * h) = doubled g * doubled h

private theorem quaternionErased_fails : ¬ quaternionArena.Law quaternionErased := by
  intro h
  have hn : Quaternion.normSq (0 : Quaternion ℝ) = 1 := (h.2 1).2.1
  simp at hn

def quaternionSource : Registration quaternionArena (type_of% @golden_quaternion_embedding) where
  actual := quaternionActual
  bridge := Iff.rfl
  variation := ⟨golden_quaternion_embedding, quaternionErased, quaternionErased_fails⟩
  sensitivity := one_readout_sensitive quaternionArena quaternionActual quaternionErased
    inferInstance inferInstance quaternionErased_fails
  dependence := by
    intro _
    exact ⟨(), 1, minusOne, fun h => (by decide : (1 : BinaryIcosahedral) ≠ minusOne)
      (golden_quaternion_embedding.1 h)⟩

def quaternionRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@golden_quaternion_embedding) (Realization quaternionSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Algebra.IcosahedralRotors.BinaryIcosahedralD5.golden_quaternion_embedding.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Algebra.IcosahedralRotors.BinaryIcosahedralD5.quaternionSource
  realizationSource := none
  generated := false
  arena := .source ⟨quaternionArena⟩
  objectArena := .source ⟨quaternionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source quaternionArena ⟨quaternionSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize quaternionSignature (fun _ _ g => toQuaternion g) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.IcosahedralRotors.BinaryIcosahedralD5
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev conjugationSignature : Signature where
  Params := BinaryIcosahedral
  State _ := Fin 5
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Finset BinaryIcosahedral
  Anchor := Empty
  finiteAnchor := inferInstance

private def conjugationActual : Realization conjugationSignature :=
  realize conjugationSignature (fun _ g k => conjugateSet g (hurwitzConjugate k))
    (fun e => nomatch e)

private def conjugationErased : Realization conjugationSignature :=
  realize conjugationSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev conjugationArena : Arena where
  signature := conjugationSignature
  Law F := Fintype.card BinaryIcosahedral = 120 ∧ Function.Injective hurwitzConjugate ∧
    (∀ (g : BinaryIcosahedral) (k : Fin 5),
      F.readout () g k = hurwitzConjugate ((π g).val k)) ∧
    Function.Surjective π ∧ (π.ker : Set BinaryIcosahedral) = {1, minusOne} ∧
    Nat.card π.ker = 2

private theorem conjugationErased_fails : ¬ conjugationArena.Law conjugationErased := by
  intro h
  have bad_at (g : BinaryIcosahedral) : False := by
    have ha : (∅ : Finset BinaryIcosahedral) = hurwitzConjugate ((π g).val 0) :=
      h.2.2.1 g 0
    have hb : (∅ : Finset BinaryIcosahedral) = hurwitzConjugate ((π g).val 1) :=
      h.2.2.1 g 1
    exact (by decide : (0 : Fin 5) ≠ 1) ((π g).val.injective (h.2.1 (ha.symm.trans hb)))
  exact bad_at 1

def conjugationSource : Registration conjugationArena (type_of% @icosahedral_double_cover) where
  actual := conjugationActual
  bridge := Iff.rfl
  variation := ⟨icosahedral_double_cover, conjugationErased, conjugationErased_fails⟩
  sensitivity := one_readout_sensitive conjugationArena conjugationActual conjugationErased
    inferInstance inferInstance conjugationErased_fails
  dependence := by
    intro _
    have distinct (g : BinaryIcosahedral) :
        conjugateSet g (hurwitzConjugate 0) ≠ conjugateSet g (hurwitzConjugate 1) := by
      intro h
      have h₀ := icosahedral_double_cover.2.2.1 g 0
      have h₁ := icosahedral_double_cover.2.2.1 g 1
      exact (by decide : (0 : Fin 5) ≠ 1)
        ((π g).val.injective (icosahedral_double_cover.2.1 (h₀.symm.trans (h.trans h₁))))
    exact ⟨1, 0, 1, distinct 1⟩

def conjugationRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@icosahedral_double_cover) (Realization conjugationSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Algebra.IcosahedralRotors.BinaryIcosahedralD5.icosahedral_double_cover.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Algebra.IcosahedralRotors.BinaryIcosahedralD5.conjugationSource
  realizationSource := none
  generated := false
  arena := .source ⟨conjugationArena⟩
  objectArena := .source ⟨conjugationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source conjugationArena ⟨conjugationSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize conjugationSignature (fun _ g k => conjugateSet g (hurwitzConjugate k))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.IcosahedralRotors.BinaryIcosahedralD5
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "arg", "fn", "arg", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev generationSignature : Signature where
  Params := Unit
  State _ := BinaryIcosahedral
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := alternatingGroup (Fin 5)
  Anchor := Empty
  finiteAnchor := inferInstance

private def generationActual : Realization generationSignature :=
  realize generationSignature (fun _ _ g => π g) (fun e => nomatch e)

private def generationErased : Realization generationSignature :=
  realize generationSignature (fun _ _ _ => π d) (fun e => nomatch e)

private abbrev generationArena : Arena where
  signature := generationSignature
  Law F := s = c * d ∧ t = c * d * d ∧
    Subgroup.closure ({c, d} : Set BinaryIcosahedral) = ⊤ ∧
    Subgroup.closure ({F.readout () () c, π d} : Set (alternatingGroup (Fin 5))) = ⊤ ∧
    commutator BinaryIcosahedral = ⊤ ∧ commutator (alternatingGroup (Fin 5)) = ⊤ ∧
    ¬ Group.IsSolvable BinaryIcosahedral ∧ ¬ Group.IsSolvable (alternatingGroup (Fin 5))

private theorem generationErased_fails : ¬ generationArena.Law generationErased := by
  intro h
  have hgen : Subgroup.closure ({π d, π d} : Set (alternatingGroup (Fin 5))) = ⊤ :=
    h.2.2.2.1
  have : IsCyclic (alternatingGroup (Fin 5)) := by
    apply isCyclic_iff_exists_zpowers_eq_top.2
    refine ⟨π d, ?_⟩
    simpa [Subgroup.zpowers_eq_closure] using hgen
  exact h.2.2.2.2.2.2.2 inferInstance

def generationSource : Registration generationArena
    (type_of% @commutator_generation_and_perfection) where
  actual := generationActual
  bridge := Iff.rfl
  variation := ⟨commutator_generation_and_perfection, generationErased, generationErased_fails⟩
  sensitivity := one_readout_sensitive generationArena generationActual generationErased
    inferInstance inferInstance generationErased_fails
  dependence := by
    intro _
    have hA : Nontrivial (alternatingGroup (Fin 5)) := by
      classical
      apply Fintype.one_lt_card_iff_nontrivial.1
      rw [card_alternatingGroup]
      decide
    obtain ⟨a, b, hab⟩ := hA.exists_pair_ne
    obtain ⟨g, hg⟩ := icosahedral_double_cover.2.2.2.1 a
    obtain ⟨h, hh⟩ := icosahedral_double_cover.2.2.2.1 b
    exact ⟨(), g, h, fun he => hab (hg.symm.trans (he.trans hh))⟩

def generationRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@commutator_generation_and_perfection) (Realization generationSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Algebra.IcosahedralRotors.BinaryIcosahedralD5.commutator_generation_and_perfection.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Algebra.IcosahedralRotors.BinaryIcosahedralD5.generationSource
  realizationSource := none
  generated := false
  arena := .source ⟨generationArena⟩
  objectArena := .source ⟨generationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source generationArena ⟨generationSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize generationSignature (fun _ _ g => π g) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.IcosahedralRotors.BinaryIcosahedralD5
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "arg", "fn", "arg", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.IcosahedralRotors.BinaryIcosahedralD5
