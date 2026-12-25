import D5.S3.Quantum.Algebra.AffineWalsh.WalshUnitarySectors
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the actual Walsh coordinate matrix of an original-coordinate operator. -/

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.WalshUnitarySectors

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit Matrix

set_option autoImplicit false

noncomputable section

private abbrev walshSignature : Signature :=
  signature Unit (fun _ => Matrix Cell Cell ℂ) (fun _ => Matrix Cell Cell ℂ)

private def actual : Realization walshSignature :=
  realize walshSignature (fun _ _ M => walshCoordinatesOver ℂ M) (fun e => nomatch e)

private def erased : Realization walshSignature :=
  realize walshSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := walshSignature
  Law R := ∀ M : Matrix Cell Cell ℂ,
    (M ∈ LinearMap.range (affineCoefficients ℂ) ∧ Mᴴ * M = 1) ↔
    ∃! B : ∀ s : Sector, Matrix.unitaryGroup (SectorBasis s) ℂ,
      blockDiagonal' (fun s => (B s : Matrix (SectorBasis s) (SectorBasis s) ℂ)) =
        Matrix.reindex walshSectorCoordinates walshSectorCoordinates (R.readout () () M)

private theorem erased_law : ¬ arena.Law erased := by
  intro bad
  have hOne : (1 : Matrix Cell Cell ℂ) ∈ LinearMap.range (affineCoefficients ℂ) :=
    (mem_affineUnitarySubgroup_iff (1 : Matrix.unitaryGroup Cell ℂ)).mp affineUnitarySubgroup.one_mem
  have factors := (bad 1).mp ⟨hOne, by simp⟩
  have zeroUnitary := ((walsh_unitary_factorization (0 : Matrix Cell Cell ℂ)).mpr factors).1
  simp at zeroUnitary

private theorem actual_dependence : ObservationalDependence walshSignature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change walshCoordinatesOver ℂ 0 ≠ walshCoordinatesOver ℂ 1
  exact fun h => zero_ne_one ((walshCoordinatesOver ℂ).injective h)

def family : Registration arena (type_of% @affine_unitary_factorization) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@affine_unitary_factorization, erased, erased_law⟩
  sensitivity := sensitivity arena.Law actual erased erased_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@affine_unitary_factorization) (Realization walshSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.affine_unitary_factorization.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.WalshUnitarySectors.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize walshSignature (fun _ _ M => walshCoordinatesOver ℂ M) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.WalshUnitarySectors
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.WalshUnitarySectors

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.WalshUnitarySectors.SectorDimension

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev maskSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Cell) (fun _ => Sector)

private def mask : Realization maskSignature :=
  realize _ (fun _ _ i => walshMask i) (fun e => nomatch e)

private def constantMask : Realization maskSignature :=
  realize _ (fun _ _ _ => (true, true, true)) (fun e => nomatch e)

private theorem mask_depends : ObservationalDependence maskSignature mask := by
  rintro ⟨⟩
  exact ⟨(), (0, 0, 0), (1, 0, 0), by decide +kernel⟩

private abbrev arena : Arena where
  signature := maskSignature
  Law R := ∀ s : Sector,
      Fintype.card {i : Cell // R.readout () () i = s} =
        (if s.1 then 1 else 3) * (if s.2.1 then 1 else 3) * (if s.2.2 then 1 else 3)

private theorem erased_fails : ¬ arena.Law constantMask := by
  intro law
  let s : Sector := (false, true, true)
  have h := law s
  let : IsEmpty {i : Cell // constantMask.readout () () i = s} :=
    ⟨fun i => (by decide : (true, true, true) ≠ s) i.property⟩
  rw [Fintype.card_eq_zero] at h
  exact (by decide : (0 : Nat) ≠ 3) h

def family : Registration arena (type_of% @walsh_sector_cardinality) where
  actual := mask
  bridge := Iff.rfl
  variation := ⟨@walsh_sector_cardinality, constantMask, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law mask constantMask erased_fails
  dependence := mask_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@walsh_sector_cardinality) (Realization maskSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.walsh_sector_cardinality.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.WalshUnitarySectors.SectorDimension.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize maskSignature mask.readout mask.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.WalshUnitarySectors
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Algebra.AffineWalsh.WalshUnitarySectors.SectorDimension

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.WalshUnitarySectors.WalshFactorization

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev SectorIndex := Σ s : Sector, SectorBasis s

private abbrev reindexSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Matrix Cell Cell ℂ)
    (fun _ => Matrix SectorIndex SectorIndex ℂ)

private def reindexing : Realization reindexSignature :=
  realize _ (fun _ _ M => Matrix.reindex walshSectorCoordinates walshSectorCoordinates M)
    (fun e => nomatch e)

private def collapse : Realization reindexSignature :=
  realize _ (fun _ _ _ => 0) (fun e => nomatch e)

private theorem reindex_depends : ObservationalDependence reindexSignature reindexing := by
  rintro ⟨⟩
  refine ⟨(), 0, 1, ?_⟩
  exact fun h => zero_ne_one ((Matrix.reindex walshSectorCoordinates walshSectorCoordinates).injective h)

private abbrev arena : Arena where
  signature := reindexSignature
  Law R := ∀ M : Matrix Cell Cell ℂ,
      (Mᴴ * M = 1 ∧ (∀ i j, ¬ SupportIncluded i j → M i j = 0)) ↔
      ∃! B : ∀ s : Sector, Matrix.unitaryGroup (SectorBasis s) ℂ,
        blockDiagonal' (fun s => (B s : Matrix (SectorBasis s) (SectorBasis s) ℂ)) =
          R.readout () () M

private theorem erased_fails : ¬ arena.Law collapse := by
  intro h
  have hSupport : ∀ i j, ¬ SupportIncluded i j → (1 : Matrix Cell Cell ℂ) i j = 0 := by
    intro i j off
    apply Matrix.one_apply_ne
    intro eq
    subst j
    exact off ⟨id, id, id⟩
  have factors := (h 1).mp ⟨by simp, hSupport⟩
  have hz := ((walsh_unitary_factorization (0 : Matrix Cell Cell ℂ)).mpr factors).1
  simp at hz

def family : Registration arena (type_of% @walsh_unitary_factorization) where
  actual := reindexing
  bridge := Iff.rfl
  variation := ⟨@walsh_unitary_factorization, collapse, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law reindexing collapse erased_fails
  dependence := reindex_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@walsh_unitary_factorization) (Realization reindexSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.walsh_unitary_factorization.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.WalshUnitarySectors.WalshFactorization.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reindexSignature reindexing.readout reindexing.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.WalshUnitarySectors
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Algebra.AffineWalsh.WalshUnitarySectors.WalshFactorization

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.WalshUnitarySectors.SubgroupMembership

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev U := Matrix.unitaryGroup Cell ℂ

private abbrev subgroupSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Subgroup U)
    (fun _ => U → Prop)

private def membership : Realization subgroupSignature :=
  realize _ (fun _ _ S u => u ∈ S) (fun e => nomatch e)

private def erasedMembership : Realization subgroupSignature :=
  realize _ (fun _ _ _ _ => False) (fun e => nomatch e)

private def signedIdentity : U :=
  ⟨-1, (Matrix.mem_unitaryGroup_iff').mpr (by simp)⟩

private theorem signedIdentity_ne_one : signedIdentity ≠ 1 := by
  intro eq
  have h := congrArg (fun u : U => (u : Matrix Cell Cell ℂ) (0,0,0) (0,0,0)) eq
  change -(1 : Matrix Cell Cell ℂ) (0,0,0) (0,0,0) =
    (1 : Matrix Cell Cell ℂ) (0,0,0) (0,0,0) at h
  rw [Matrix.one_apply_eq] at h
  exact (by norm_num : (-1 : ℂ) ≠ 1) h

private theorem membership_depends : ObservationalDependence subgroupSignature membership := by
  rintro ⟨⟩
  refine ⟨(), affineUnitarySubgroup, ⊥, ?_⟩
  intro eq
  have hm : signedIdentity ∈ affineUnitarySubgroup := by
    apply (mem_affineUnitarySubgroup_iff _).mpr
    change (-1 : Matrix Cell Cell ℂ) ∈ LinearMap.range (affineCoefficients ℂ)
    exact Submodule.neg_mem _ ((mem_affineUnitarySubgroup_iff (1 : U)).mp affineUnitarySubgroup.one_mem)
  have h := congrFun eq signedIdentity
  exact signedIdentity_ne_one (Subgroup.mem_bot.mp (Eq.mp h hm))

private abbrev arena : Arena where
  signature := subgroupSignature
  Law R := ∀ u : U, R.readout () () affineUnitarySubgroup u ↔
      (u : Matrix Cell Cell ℂ) ∈ LinearMap.range (affineCoefficients ℂ)

private theorem erased_fails : ¬ arena.Law erasedMembership := by
  intro h
  exact (h 1).mpr ((mem_affineUnitarySubgroup_iff (1 : U)).mp affineUnitarySubgroup.one_mem)

def family : Registration arena (type_of% @mem_affineUnitarySubgroup_iff) where
  actual := membership
  bridge := Iff.rfl
  variation := ⟨@mem_affineUnitarySubgroup_iff, erasedMembership, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law membership erasedMembership erased_fails
  dependence := membership_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_affineUnitarySubgroup_iff) (Realization subgroupSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.mem_affineUnitarySubgroup_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.WalshUnitarySectors.SubgroupMembership.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize subgroupSignature membership.readout membership.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.WalshUnitarySectors
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Algebra.AffineWalsh.WalshUnitarySectors.SubgroupMembership
