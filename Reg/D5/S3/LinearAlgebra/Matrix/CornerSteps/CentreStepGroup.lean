import D5.S3.LinearAlgebra.Matrix.CornerSteps.CentreStepGroup
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registrations for the groups generated with the centre step. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CentreStepGroup

open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.LabelRepresentation
open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.CentreStepGroup
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open _root_.Matrix hiding transvection
open _root_.Matrix.SpecialLinearGroup (transvection)
open _root_.Matrix (GeneralLinearGroup)
open scoped MatrixGroups

universe v

/-- The integers in an arbitrary universe. -/
private abbrev Z := ULift.{v} ℤ

private theorem bijective_algebraMap : Function.Bijective (algebraMap ℤ Z.{v}) := by
  have h : ∀ z : ℤ, (algebraMap ℤ Z.{v} z).down = z := fun z => by simp
  exact ⟨fun x y e => by rw [← h x, ← h y, e], fun y => ⟨y.down, ULift.down_injective (h _)⟩⟩

private instance : IsLocalization.Away (((0 : ℕ) : ℤ) - 1) Z.{v} :=
  IsLocalization.away_of_isUnit_of_bijective _ (by simp) bijective_algebraMap

private instance : IsLocalization.Away (((2 : ℕ) : ℤ) - 1) Z.{v} :=
  IsLocalization.away_of_isUnit_of_bijective _ (by norm_num) bijective_algebraMap

private theorem neg_one_ne_one : (-1 : Z.{v}ˣ) ≠ 1 := by
  intro h
  have h1 := congrArg (fun u : Z.{v}ˣ => (u : Z.{v}).down) h
  change (-1 : ℤ) = 1 at h1
  exact absurd h1 (by decide)

private theorem pivotUnit_two : pivotUnit 2 Z.{v} = 1 := by
  apply Units.ext
  change ((2 : ℕ) : Z.{v}) - 1 = 1
  norm_num

private theorem centre_zero : (-1 : Z.{v}ˣ) ^ (0 + 1) * pivotUnit 0 Z.{v} = 1 := by
  apply Units.ext
  change ((-1 : Z.{v}ˣ) ^ (0 + 1) : Z.{v}ˣ) * (((0 : ℕ) : Z.{v}) - 1) = 1
  simp

private theorem det_swap :
    GeneralLinearGroup.det (GeneralLinearGroup.swap Z.{v} (0 : Fin 2) 1) = -1 := by
  apply Units.ext
  change (Matrix.swap Z.{v} (0 : Fin 2) 1).det = _
  rw [Matrix.swap, Matrix.det_permutation, Equiv.Perm.sign_swap (by decide)]
  simp

private theorem dependence_det :
    GeneralLinearGroup.det (1 : GL (Fin 2) Z.{v}) ≠
      GeneralLinearGroup.det (GeneralLinearGroup.swap Z.{v} (0 : Fin 2) 1) := by
  rw [det_swap, map_one]
  exact neg_one_ne_one.symm

private theorem zero_ne : ¬ Nat.zero = 2 := by decide

private theorem one_ne : ¬ Nat.zero.succ = 2 := by decide

private theorem two_eq : Nat.zero.succ.succ = 2 := rfl

private theorem succ_ne (n : ℕ) : ¬ n.succ.succ.succ = 2 := by omega

/-- Equality with two is decided by cases. -/
private def decTwo (n : ℕ) : Decidable (n = 2) :=
  Nat.casesOn n (.isFalse zero_ne) fun n => Nat.casesOn n (.isFalse one_ne) fun n =>
    Nat.casesOn n (.isTrue two_eq) fun n => .isFalse (succ_ne n)

namespace CentreGroup

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, Σ R : Type v, CommRing R)
    (fun p => letI := p.2.2; GL (Fin p.1) p.2.1)
    (fun p => letI := p.2.2; p.2.1ˣ)

private def actual : Realization sig.{v} :=
  realize sig (fun _ p x =>
    letI := p.2.2; GeneralLinearGroup.det x) (fun e => nomatch e)

private def rejected : Realization sig.{v} :=
  realize sig (fun _ p _ =>
    letI := p.2.2; (-1 : p.2.1ˣ)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{v}
  Law ρ := ∀ {n : ℕ} {R : Type v} [i₁ : CommRing R]
    [IsLocalization.Away ((n : ℤ) - 1) R] (g : GL (Fin n) R),
      g ∈ centreGroup n R ↔
        (∃ t : ℤ, ρ.readout () ⟨n, R, i₁⟩ g = ((-1) ^ (n + 1) * pivotUnit n R) ^ t) ∧
          ∀ he : Even n, ∃ σ : Equiv.Perm (Fin (n + 2)),
            g.1.map (residueTwo he R) = (labelRep he σ).1

private theorem rejected_law : ¬ arena.{v}.Law rejected := by
  intro h
  obtain ⟨⟨t, ht⟩, -⟩ := (h (n := 0) (R := Z.{v}) 1).1 (one_mem _)
  rw [centre_zero, one_zpow] at ht
  exact neg_one_ne_one ht

private theorem dependence : ObservationalDependence sig.{v} actual := by
  intro _
  exact ⟨⟨2, Z.{v}, inferInstance⟩, 1, GeneralLinearGroup.swap Z.{v} 0 1, dependence_det⟩

def source : Registration arena.{v} (type_of% @mem_centreGroup_iff.{v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_centreGroup_iff.{v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_centreGroup_iff.{v}) (Realization sig.{v}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.CentreStepGroup.mem_centreGroup_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CentreStepGroup.CentreGroup.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{v}⟩
  objectArena := .source ⟨arena.{v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{v} ⟨source.{v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p x =>
    letI := p.2.2; GeneralLinearGroup.det x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.CentreStepGroup
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg", "arg", "body",
          "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CentreGroup

namespace CentreSwapGroup

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, Σ R : Type v, CommRing R)
    (fun p => letI := p.2.2; GL (Fin p.1) p.2.1)
    (fun p => letI := p.2.2; p.2.1ˣ)

private def actual : Realization sig.{v} :=
  realize sig (fun _ p x =>
    letI := p.2.2; GeneralLinearGroup.det x) (fun e => nomatch e)

private def rejected : Realization sig.{v} :=
  realize sig (fun _ p _ =>
    letI := p.2.2; (-1 : p.2.1ˣ)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{v}
  Law ρ := ∀ {n : ℕ} {R : Type v} [i₁ : CommRing R]
    [IsLocalization.Away ((n : ℤ) - 1) R] {i j : Fin n}
      (_ : i ≠ j) (g : GL (Fin n) R),
      g ∈ centreSwapGroup n R i j ↔
        (∃ t : ℤ, ρ.readout () ⟨n, R, i₁⟩ g = pivotUnit n R ^ t ∨
          GeneralLinearGroup.det g = -pivotUnit n R ^ t) ∧
          ∀ he : Even n, ∃ σ : Equiv.Perm (Fin (n + 2)),
            g.1.map (residueTwo he R) = (labelRep he σ).1

private theorem rejected_law : ¬ arena.{v}.Law rejected := by
  intro h
  obtain ⟨⟨t, ht⟩, -⟩ := (h (n := 2) (R := Z.{v}) (i := 0) (j := 1) (by decide) 1).1 (one_mem _)
  rw [pivotUnit_two, one_zpow, map_one] at ht
  rcases ht with ht | ht
  · exact neg_one_ne_one ht
  · exact neg_one_ne_one ht.symm

private theorem dependence : ObservationalDependence sig.{v} actual := by
  intro _
  exact ⟨⟨2, Z.{v}, inferInstance⟩, 1, GeneralLinearGroup.swap Z.{v} 0 1, dependence_det⟩

def source : Registration arena.{v} (type_of% @mem_centreSwapGroup_iff.{v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_centreSwapGroup_iff.{v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_centreSwapGroup_iff.{v}) (Realization sig.{v}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.CentreStepGroup.mem_centreSwapGroup_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CentreStepGroup.CentreSwapGroup.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{v}⟩
  objectArena := .source ⟨arena.{v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{v} ⟨source.{v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p x =>
    letI := p.2.2; GeneralLinearGroup.det x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.CentreStepGroup
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn",
          "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CentreSwapGroup

namespace WholeGroup

private abbrev sig : Signature :=
  signature (Unit)
    (fun _ => ℕ)
    (fun _ => Bool)

private def actual : Realization sig :=
  realize sig (fun _ _ x =>
    @decide (x = 2) (decTwo x)) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ =>
    false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law ρ := ∀ {n : ℕ} {R : Type v} [CommRing R]
    [IsLocalization.Away ((n : ℤ) - 1) R] {i j : Fin n}
      (_ : i ≠ j), centreSwapGroup n R i j = ⊤ ↔ ρ.readout () () n = true ∨ n = 3

private theorem rejected_law : ¬ arena.{v}.Law rejected := by
  intro h
  exact absurd ((h (n := 2) (R := Z.{v}) (i := 0) (j := 1) (by decide)).1
    ((centreSwapGroup_eq_top_iff (by decide)).2 (Or.inl rfl)))
    (fun h1 => h1.elim Bool.false_ne_true (by decide))

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 4, 2, fun h => ?_⟩
  have h1 : (4 : ℕ) = 2 := @of_decide_eq_true _ (decTwo 4)
    (h.trans (@decide_eq_true _ (decTwo 2) rfl))
  exact absurd h1 (by decide)

private theorem bridge :
    (type_of% @centreSwapGroup_eq_top_iff.{v}) ↔ arena.{v}.Law actual :=
  ⟨fun h n R _ _ _ _ hij => (h (n := n) (R := R) hij).trans
      (or_congr (@decide_eq_true_iff _ (decTwo n)).symm Iff.rfl),
    fun h n R _ _ _ _ hij => (h (n := n) (R := R) hij).trans
      (or_congr (@decide_eq_true_iff _ (decTwo n)) Iff.rfl)⟩

def source : Registration arena.{v} (type_of% @centreSwapGroup_eq_top_iff.{v}) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.{v}.1 @centreSwapGroup_eq_top_iff.{v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@centreSwapGroup_eq_top_iff.{v}) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.CentreStepGroup.centreSwapGroup_eq_top_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CentreStepGroup.WholeGroup.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{v}⟩
  objectArena := .source ⟨arena.{v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{v} ⟨source.{v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x =>
    @decide (x = 2) (decTwo x)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.CentreStepGroup
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WholeGroup

end Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CentreStepGroup
