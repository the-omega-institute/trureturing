import D5.S3.Topology.Quandles.AffineClosedColoringSpectrum
import Reg.Support.DependentFamily
import Reg.Support.UniverseSingleReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.ULift
import Mathlib.Data.ZMod.Basic

/-! The count readout varies the power of the actual affine braid while keeping
the entire field, color module and invertible transport fixed. -/

namespace Reg.D5.S3.Topology.Quandles.AffineClosedColoringSpectrum

open LeanInformationAudit
open _root_.D5.S3.Topology.QuandleMarkovColoring
open _root_.D5.S3.Topology.Quandles.AffineClosedColoringSpectrum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

universe u v

structure Inputs where
  K : Type u
  V : Type v
  fieldK : Field K
  groupV : AddCommGroup V
  moduleV : @Module K V fieldK.toSemiring groupV.toAddCommMonoid
  finiteK : Finite K
  finiteV : letI := fieldK; letI := groupV; letI := moduleV; Module.Finite K V
  t : letI := fieldK; letI := groupV; letI := moduleV; V ≃ₗ[K] V

attribute [instance] Inputs.fieldK Inputs.groupV Inputs.moduleV Inputs.finiteK Inputs.finiteV

abbrev signature : Signature where
  Params := Inputs.{u,v}
  State := fun _ => ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev actual : Realization signature.{u,v} :=
  realize signature (fun _ P k => closedCount P.t k) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ P k, R.readout () P k =
    Nat.card P.K ^ (Module.finrank P.K P.V +
      Module.finrank P.K (LinearMap.ker (geometricSum P.t k)))

private theorem bridge : (type_of% (@coloring_count_eq.{u,v})) ↔ arena.{u,v}.Law actual.{u,v} := by
  constructor
  · intro h P k
    exact h P.t k
  · intro h K V fieldK groupV moduleV finiteK finiteV t k
    exact h ⟨K, V, fieldK, groupV, moduleV, finiteK, finiteV, t⟩ k

private def rejected : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private def probe : Inputs.{u,v} where
  K := ULift.{u} (ZMod 2)
  V := ULift.{v} (ZMod 2)
  fieldK := inferInstance
  groupV := inferInstance
  moduleV := inferInstance
  finiteK := inferInstance
  finiteV := inferInstance
  t := LinearEquiv.refl _ _

private theorem rejection : ¬ arena.{u,v}.Law rejected.{u,v} := by
  intro h
  have hp := h probe.{u,v} 1
  change (0 : ℕ) = _ at hp
  exact (Nat.ne_of_gt (pow_pos (Finite.card_pos (α := probe.{u,v}.K)) _)) hp.symm

private theorem dependence : ObservationalDependence signature.{u,v} actual.{u,v} := by
  intro i
  refine ⟨probe.{u,v}, 0, 1, ?_⟩
  change closedCount probe.{u,v}.t 0 ≠ closedCount probe.{u,v}.t 1
  rw [coloring_count_eq, coloring_count_eq]
  have h0 : geometricSum probe.{u,v}.t 0 = 0 := by simp [geometricSum]
  have h1 : geometricSum probe.{u,v}.t 1 = LinearMap.id := by
    rw [geometricSum, Finset.sum_range_one, pow_zero, Module.End.one_eq_id]
  rw [h0, h1, LinearMap.ker_zero, LinearMap.ker_id, finrank_top, finrank_bot, add_zero]
  intro h
  have hK : 1 < Nat.card probe.{u,v}.K := Finite.one_lt_card
  letI : Nontrivial probe.{u,v}.V := inferInstanceAs (Nontrivial (ULift.{v} (ZMod 2)))
  have hdim : 0 < Module.finrank probe.{u,v}.K probe.{u,v}.V := Module.finrank_pos
  have := Nat.pow_right_injective (Nat.succ_le_iff.mpr hK) h
  omega

def family : Registration arena.{u,v} (type_of% (@coloring_count_eq.{u,v})) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp coloring_count_eq, rejected, rejection⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejection⟩
      intro j h
      exact (h (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coloring_count_eq.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `D5.S3.Topology.Quandles.AffineClosedColoringSpectrum.coloring_count_eq.__information_unit
  realizationName := `Reg.D5.S3.Topology.Quandles.AffineClosedColoringSpectrum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨family.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ P k => closedCount P.t k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Quandles.AffineClosedColoringSpectrum
    definition := none
    coordinates := #[0, 1, 5, 6, 7]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","fn","arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace CountEquality

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ n expected => n = expected) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    [Finite K] [Module.Finite K V] (t : V ≃ₗ[K] V) (k : ℕ),
    R.readout () () (closedCount t k)
      (Nat.card K ^ (Module.finrank K V + Module.finrank K (LinearMap.ker (geometricSum t k))))

private theorem rejection : ¬ arena.{u,v}.Law rejected := by
  intro h
  exact h probe.{u,v}.t 1

theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, fun h => ?_⟩
  have hzero : (1 : ℕ) = 0 := Eq.mp (congrFun h 0) rfl
  exact Nat.one_ne_zero hzero

def evidence : Registration arena.{u,v} (type_of% (@coloring_count_eq.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coloring_count_eq.{u,v}, rejected, rejection⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u,v}.Law
    actual rejected rejection
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coloring_count_eq.{u,v}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Topology.Quandles.AffineClosedColoringSpectrum.CountEquality.unit
  realizationName := `Reg.D5.S3.Topology.Quandles.AffineClosedColoringSpectrum.CountEquality.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨evidence.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n expected => n = expected) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Quandles.AffineClosedColoringSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","fn","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CountEquality

namespace SignedCountEquality

open CountEquality (signature actual rejected dependence)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    [Finite K] [Module.Finite K V] (t : V ≃ₗ[K] V) (k : ℤ),
    letI := affineQuandle t
    letI : Finite V := Module.finite_of_finite K
    R.readout () () (coloringCount V ⟨⟨2, by decide⟩, generator ^ k⟩)
      (Nat.card K ^ (Module.finrank K V +
        Module.finrank K (LinearMap.ker (geometricSum t k.natAbs))))

private theorem rejection : ¬ arena.{u,v}.Law rejected := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact h (LinearEquiv.refl (ULift.{u} (ZMod 2)) (ULift.{v} (ZMod 2))) 0

def evidence : Registration arena.{u,v} (type_of% (@coloring_count_zpow.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coloring_count_zpow.{u,v}, rejected, rejection⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u,v}.Law
    actual rejected rejection
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coloring_count_zpow.{u,v}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Topology.Quandles.AffineClosedColoringSpectrum.SignedCountEquality.unit
  realizationName := `Reg.D5.S3.Topology.Quandles.AffineClosedColoringSpectrum.SignedCountEquality.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨evidence.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n expected => n = expected) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Quandles.AffineClosedColoringSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","fn","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end SignedCountEquality

end
end Reg.D5.S3.Topology.Quandles.AffineClosedColoringSpectrum
