import D5.S3.Combinatorics.Graph.BalancedDoubleStars.SmallLeafCases
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The omitted color graph as a readout of the spanning-copy law. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.BalancedDoubleStars.SmallLeafCases

open _root_.D5.S3.Combinatorics.Graph.BalancedDoubleStars
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout
open SimpleGraph LeanInformationAudit

private abbrev Host (a : ℕ) := Fin (2 * a + 2)

private abbrev copySignature (a : ℕ) :=
  signature (Coloring a) (fun _ => Fin 3) (fun _ => SimpleGraph (Host a))

private def copyActual (a : ℕ) : Realization (copySignature a) :=
  realize (copySignature a) (fun _ χ c => χ.labelGraph c) (fun e => nomatch e)

private def copyRejected (a : ℕ) : Realization (copySignature a) :=
  realize (copySignature a) (fun _ _ _ => ⊤) (fun e => nomatch e)

private def copyArena (a : ℕ) : Arena where
  signature := copySignature a
  Law R := ∀ χ : Coloring a, ∃ (c : Fin 3) (f : DoubleStarVertices a ≃ Host a),
    (doubleStar a).map f.toEmbedding ≤ (R.readout () χ c)ᶜ

private theorem copyRejected_fails (a : ℕ) : ¬ (copyArena a).Law (copyRejected a) := by
  intro h
  obtain ⟨_, f, hf⟩ := h (fun _ => 0)
  change (doubleStar a).map f.toEmbedding ≤ (⊤ : SimpleGraph (Host a))ᶜ at hf
  have center : (doubleStar a).Adj (.inl false) (.inl true) := Bool.false_ne_true
  have impossible := (map_le_iff_le_comap.mp hf) center
  change ((⊤ : SimpleGraph (Host a))ᶜ).Adj (f (.inl false)) (f (.inl true)) at impossible
  simp at impossible

private theorem copyActual_depends (a : ℕ) : ObservationalDependence (copySignature a)
    (copyActual a) := by
  intro _
  let mono : Coloring a := fun _ => 0
  refine ⟨mono, 0, 1, ?_⟩
  change mono.labelGraph 0 ≠ mono.labelGraph 1
  let y : Host a := ⟨1, by omega⟩
  have hy : (0 : Host a) ≠ y := by
    intro h
    have he := congrArg Fin.val h
    change 0 = 1 at he
    cases he
  intro he
  have h0 : (mono.labelGraph 0).Adj 0 y := by
    rw [EdgeLabeling.labelGraph_adj]
    exact ⟨hy, rfl⟩
  have h1 : ¬ (mono.labelGraph 1).Adj 0 y := by
    rw [EdgeLabeling.labelGraph_adj]
    rintro ⟨_, h⟩
    change (0 : Fin 3) = 1 at h
    exact (by decide : (0 : Fin 3) ≠ 1) h
  exact h1 (he ▸ h0)

private def oneArena := copyArena 1
private def twoArena := copyArena 2

def oneFamily : Registration oneArena (type_of% has_spanning_copy_one) where
  actual := copyActual 1
  bridge := Iff.rfl
  variation := ⟨has_spanning_copy_one, copyRejected 1, copyRejected_fails 1⟩
  sensitivity := sensitivity _ _ _ (copyRejected_fails 1)
  dependence := copyActual_depends 1

def twoFamily : Registration twoArena (type_of% has_spanning_copy_two) where
  actual := copyActual 2
  bridge := Iff.rfl
  variation := ⟨has_spanning_copy_two, copyRejected 2, copyRejected_fails 2⟩
  sensitivity := sensitivity _ _ _ (copyRejected_fails 2)
  dependence := copyActual_depends 2

def oneAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    has_spanning_copy_one (Realization (copySignature 1)) Unit Unit where
  unitName := Lean.Name.str ``has_spanning_copy_one "__information_unit"
  realizationName := ``oneFamily
  realizationSource := none
  generated := false
  arena := .source ⟨oneArena⟩
  objectArena := .source ⟨oneArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source (oneArena) ⟨oneFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (copySignature 1) (fun _ χ c => χ.labelGraph c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BalancedDoubleStars.SmallLeafCases
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def twoAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    has_spanning_copy_two (Realization (copySignature 2)) Unit Unit where
  unitName := Lean.Name.str ``has_spanning_copy_two "__information_unit"
  realizationName := ``twoFamily
  realizationSource := none
  generated := false
  arena := .source ⟨twoArena⟩
  objectArena := .source ⟨twoArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source (twoArena) ⟨twoFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (copySignature 2) (fun _ χ c => χ.labelGraph c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BalancedDoubleStars.SmallLeafCases
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.BalancedDoubleStars.SmallLeafCases
