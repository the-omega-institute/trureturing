import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.Separation.FeldmanWilceRemarkTwo

set_option autoImplicit false

namespace Reg.D5.S3.Topology.Separation.FeldmanWilceRemarkTwo

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Topology.Separation.FeldmanWilceRemarkTwo
open LeanInformationAudit Set Topology.WithLowerSet

abbrev signature : Signature where
  Params := Type
  State X := TopologicalSpace X
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ X := TopologicalSpace X
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ t => t) (fun e => nomatch e)

private def indiscrete : Realization signature :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ¬ (∀ (X : Type) (t : TopologicalSpace X),
    @FiniteCliqueProperty X t → @OmegaLimitPointCompact X (R.readout () X t))

abbrev sourceScope := type_of% not_finiteCliqueProperty_imp_omegaLimitPointCompact

private abbrev LowerNat := Topology.WithLowerSet ℕ

private theorem lower_nat_not_compact : ¬ OmegaLimitPointCompact LowerNat := by
  intro h
  have hInfinite : (univ : Set LowerNat).Infinite :=
    Set.infinite_univ_iff.mpr
      (Infinite.of_injective (toLowerSet : ℕ ≃ LowerNat) toLowerSet.injective)
  obtain ⟨n, hn⟩ := h univ hInfinite
  have hOpen : IsOpen (Iic n) :=
    Topology.IsLowerSet.isOpen_iff_isLowerSet.mpr (isLowerSet_Iic n)
  have hFinite : (Iic n).Finite := by
    change (ofLowerSet ⁻¹' {i : ℕ | i ≤ ofLowerSet n}).Finite
    exact (Set.finite_le_nat (ofLowerSet n)).preimage ofLowerSet.injective.injOn
  exact hn (Iic n) (hOpen.mem_nhds (Set.mem_Iic.mpr le_rfl)) (hFinite.subset inter_subset_left)

private theorem indiscrete_compact (X : Type) :
    @OmegaLimitPointCompact X (⊤ : TopologicalSpace X) := by
  intro A hInfinite
  obtain ⟨x, _⟩ := hInfinite.nonempty
  refine ⟨x, ?_⟩
  intro U hU
  rw [nhds_top, Filter.mem_top] at hU
  simpa only [hU, univ_inter] using hInfinite

private theorem indiscrete_fails : ¬ arena.Law indiscrete :=
  fun h => h (fun X _ _ => indiscrete_compact X)

def family : Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨not_finiteCliqueProperty_imp_omegaLimitPointCompact, indiscrete, indiscrete_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨indiscrete, ?_, rfl, indiscrete_fails⟩
      intro j hji
      exact (hji (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨LowerNat, inferInstance, ⊤, ?_⟩
    change (inferInstance : TopologicalSpace LowerNat) ≠ ⊤
    intro h
    apply lower_nat_not_compact
    change @OmegaLimitPointCompact LowerNat inferInstance
    rw [h]
    exact indiscrete_compact LowerNat

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      not_finiteCliqueProperty_imp_omegaLimitPointCompact (Realization signature) Unit Unit where
  unitName := `D5.S3.Topology.Separation.FeldmanWilceRemarkTwo.not_finiteCliqueProperty_imp_omegaLimitPointCompact.__information_unit
  realizationName := `Reg.D5.S3.Topology.Separation.FeldmanWilceRemarkTwo.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Separation.FeldmanWilceRemarkTwo
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Topology.Separation.FeldmanWilceRemarkTwo
