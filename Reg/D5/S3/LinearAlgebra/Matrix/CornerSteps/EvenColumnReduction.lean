import D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registrations for the generators of the level subgroups and the reduction of even columns. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction

open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open _root_.Matrix hiding transvection
open _root_.Matrix.SpecialLinearGroup (transvection)
open scoped MatrixGroups

universe u v

/-- A two-element index type in an arbitrary universe. -/
private abbrev I := ULift.{u} (Fin 2)

private def a : I.{u} := ⟨0⟩
private def b : I.{u} := ⟨1⟩

private theorem ab : a.{u} ≠ b := fun h => absurd (congrArg ULift.down h) (by decide)

private theorem two_le_card : 2 ≤ (Finset.univ : Finset I.{u}).card := by
  rw [Finset.card_univ, Fintype.card_ulift, Fintype.card_fin]

/-- The integers in an arbitrary universe. -/
private abbrev Z := ULift.{v} ℤ

private theorem transvection_ab (r : Z.{v}) : (transvection ab.{u} r).1 a b = r := by
  rw [SpecialLinearGroup.transvection_coe, Matrix.add_apply, Matrix.one_apply_ne ab,
    Matrix.single_apply_same, zero_add]

namespace ShearAction

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ ι : Type u, Σ R : Type v, Σ _ : Fintype ι, Σ _ : DecidableEq ι,
      Σ _ : CommRing R,
      ι → R)
    (fun p => Matrix p.1 p.1 p.2.1)
    (fun p => p.1 → p.2.1)

private def actual : Realization sig.{u, v} :=
  realize sig (fun _ p x =>
    letI := p.2.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2.1
    x *ᵥ p.2.2.2.2.2) (fun e => nomatch e)

private def rejected : Realization sig.{u, v} :=
  realize sig (fun _ p _ =>
    letI := p.2.2.2.2.1; (0 : p.1 → p.2.1)) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law ρ := ∀ {ι : Type u} {R : Type v} [i₁ : Fintype ι] [i₂ : DecidableEq ι]
    [i₃ : CommRing R]
      (v w : ι → R) (h : w ⬝ᵥ v = 0) (x : ι → R),
      ρ.readout () ⟨ι, R, i₁, i₂, i₃, x⟩ (shear v w h).1 = x + (w ⬝ᵥ x) • v

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h0 := congrFun (h (ι := I.{u}) (R := Z.{v}) 0 0 (by simp) 1) a
  change (0 : Z.{v}) = 1 + _ at h0
  simp at h0

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨I.{u}, Z.{v}, inferInstance, inferInstance, inferInstance, 1⟩, 0, 1, ?_⟩
  change (0 : Matrix I.{u} I.{u} Z.{v}) *ᵥ 1 ≠ (1 : Matrix I.{u} I.{u} Z.{v}) *ᵥ 1
  intro h
  simpa using congrFun h a

def source : Registration arena.{u, v} (type_of% @shear_mulVec.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@shear_mulVec.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shear_mulVec.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction.shear_mulVec.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction.ShearAction.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p x =>
    letI := p.2.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2.1
    x *ᵥ p.2.2.2.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction
    definition := none
    coordinates := #[0, 1, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
          "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ShearAction

namespace DualVector

private abbrev sig : Signature :=
  signature (Σ ι : Type u, Σ R : Type v, Σ _ : Fintype ι, Σ _ : DecidableEq ι,
      Σ _ : CommRing R,
      Σ _ : SpecialLinearGroup ι R, ι → R)
    (fun p => p.1 → p.2.1)
    (fun p => p.2.1)

private def actual : Realization sig.{u, v} :=
  realize sig (fun _ p x =>
    letI := p.2.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2.1
    x ⬝ᵥ (p.2.2.2.2.2.1.1 *ᵥ p.2.2.2.2.2.2)) (fun e => nomatch e)

private def rejected : Realization sig.{u, v} :=
  realize sig (fun _ p _ =>
    letI := p.2.2.2.2.1; (0 : p.2.1)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v}
  Law ρ := ∀ {ι : Type u} {R : Type v} [i₁ : Fintype ι] [i₂ : DecidableEq ι]
    [i₃ : CommRing R]
      (g : SpecialLinearGroup ι R) {y : ι → R} (_ : ∃ w : ι → R, w ⬝ᵥ y = 1),
      ∃ w : ι → R, ρ.readout () ⟨ι, R, i₁, i₂, i₃, g, y⟩ w = 1

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  obtain ⟨w, hw⟩ := h (ι := I.{u}) (R := Z.{v}) 1 (y := Pi.single a 1) ⟨Pi.single a 1, by simp⟩
  exact zero_ne_one hw

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨I.{u}, Z.{v}, inferInstance, inferInstance, inferInstance, 1, Pi.single a 1⟩,
    0, Pi.single a 1, ?_⟩
  change (0 : I.{u} → Z.{v}) ⬝ᵥ ((1 : SpecialLinearGroup I.{u} Z.{v}).1 *ᵥ Pi.single a 1) ≠
    Pi.single a 1 ⬝ᵥ ((1 : SpecialLinearGroup I.{u} Z.{v}).1 *ᵥ Pi.single a 1)
  simp

def source : Registration arena.{u, v} (type_of% @exists_dual_mulVec.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_dual_mulVec.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_dual_mulVec.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction.exists_dual_mulVec.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction.DualVector.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p x =>
    letI := p.2.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2.1
    x ⬝ᵥ (p.2.2.2.2.2.1.1 *ᵥ p.2.2.2.2.2.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction
    definition := none
    coordinates := #[0, 1, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "body",
          "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DualVector

namespace BlockGenerators

private abbrev sig : Signature :=
  signature (Σ ι : Type u, Σ R : Type v, Σ _ : Fintype ι, Σ _ : DecidableEq ι,
      Σ _ : CommRing R,
      Finset ι)
    (fun p => p.2.1)
    (fun p => letI := p.2.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2.1
      Subgroup (SpecialLinearGroup p.1 p.2.1))

private def actual : Realization sig.{u, v} :=
  realize sig (fun _ p x =>
    letI := p.2.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2.1
    blockSubgroup p.2.2.2.2.2 ⊓ congruenceSubgroup x) (fun e => nomatch e)

private def rejected : Realization sig.{u, v} :=
  realize sig (fun _ p _ =>
    letI := p.2.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2.1
    ⊥) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v}
  Law ρ := ∀ {ι : Type u} {R : Type v} [i₁ : Fintype ι] [i₂ : DecidableEq ι]
    [i₃ : CommRing R]
      {S : Finset ι} {i j : ι} (_ : i ∈ S) (_ : j ∈ S) (hij : i ≠ j),
      (∀ d r : R, d ∣ r → transvection hij r ∈ ρ.readout () ⟨ι, R, i₁, i₂, i₃, S⟩ d) ∧
      (signPair hij : SpecialLinearGroup ι R) ∈ blockSubgroup S ⊓ congruenceSubgroup 2

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h1 := Subgroup.mem_bot.1
    ((h (R := Z.{v}) (Finset.mem_univ a.{u}) (Finset.mem_univ b) ab).1 1 1 dvd_rfl)
  have h2 := congrArg (fun g => g.1 a b) h1
  change (transvection ab.{u} (1 : Z.{v})).1 a b = (1 : Matrix I.{u} I.{u} Z.{v}) a b at h2
  rw [transvection_ab, Matrix.one_apply_ne ab] at h2
  exact one_ne_zero h2

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨I.{u}, Z.{v}, inferInstance, inferInstance, inferInstance, Finset.univ⟩, 0, 1, ?_⟩
  change (blockSubgroup Finset.univ ⊓ congruenceSubgroup 0 :
    Subgroup (SpecialLinearGroup I.{u} Z.{v})) ≠ blockSubgroup Finset.univ ⊓ congruenceSubgroup 1
  intro h
  have h1 := (generator_mem_block (R := Z.{v}) (Finset.mem_univ a.{u}) (Finset.mem_univ b) ab).1
    1 1 dvd_rfl
  rw [← h] at h1
  have h2 : (0 : Z.{v}) ∣ (transvection ab.{u} 1).1 a b - (1 : Matrix I.{u} I.{u} Z.{v}) a b :=
    h1.2 a b
  rw [transvection_ab, Matrix.one_apply_ne ab, sub_zero, zero_dvd_iff] at h2
  exact one_ne_zero h2

def source : Registration arena.{u, v} (type_of% @generator_mem_block.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@generator_mem_block.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@generator_mem_block.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction.generator_mem_block.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction.BlockGenerators.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p x =>
    letI := p.2.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2.1
    blockSubgroup p.2.2.2.2.2 ⊓ congruenceSubgroup x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "fn", "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BlockGenerators

namespace LevelContainment

private abbrev sig : Signature :=
  signature (Σ ι : Type u, Σ R : Type v, Σ _ : Fintype ι, Σ _ : DecidableEq ι,
      Σ _ : CommRing R,
      R)
    (fun p => Finset p.1)
    (fun p => letI := p.2.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2.1
      Subgroup (SpecialLinearGroup p.1 p.2.1))

private def actual : Realization sig.{u, v} :=
  realize sig (fun _ p x =>
    letI := p.2.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2.1
    blockSubgroup x ⊓ congruenceSubgroup p.2.2.2.2.2) (fun e => nomatch e)

private def rejected : Realization sig.{u, v} :=
  realize sig (fun _ p _ =>
    letI := p.2.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2.1
    ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v}
  Law ρ := ∀ {ι : Type u} {R : Type v} [i₁ : Fintype ι] [i₂ : DecidableEq ι]
    [i₃ : CommRing R]
      (d : R) (H : Subgroup (SpecialLinearGroup ι R)) (S : Finset ι)
      (_ : ∀ i ∈ S, ∀ j ∈ S, ∀ hij : i ≠ j, ∀ r, d ∣ r → transvection hij r ∈ H)
      (_ : ∀ S' ⊆ S, 2 ≤ S'.card → ∀ c ∈ S', ∀ y : ι → R, (∀ j ∉ S', y j = 0) →
        (∃ w : ι → R, w ⬝ᵥ y = 1) → (∀ i, d ∣ y i - (Pi.single c 1 : ι → R) i) →
        ∃ h ∈ H, h ∈ blockSubgroup S' ⊓ congruenceSubgroup d ∧ h.1 *ᵥ y = Pi.single c 1),
      ρ.readout () ⟨ι, R, i₁, i₂, i₃, d⟩ S ≤ H

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h0 := h (ι := I.{u}) (R := Z.{v}) 0 ⊥ ∅ (fun i hi => absurd hi (Finset.notMem_empty i))
    (fun S' hS hc => absurd hc (by rw [Finset.subset_empty.1 hS, Finset.card_empty]; decide))
  have h1 := Subgroup.mem_bot.1 (h0 (Subgroup.mem_top (transvection ab.{u} (1 : Z.{v}))))
  have h2 := congrArg (fun g => g.1 a b) h1
  change (transvection ab.{u} (1 : Z.{v})).1 a b = (1 : Matrix I.{u} I.{u} Z.{v}) a b at h2
  rw [transvection_ab, Matrix.one_apply_ne ab] at h2
  exact one_ne_zero h2

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨I.{u}, Z.{v}, inferInstance, inferInstance, inferInstance, 1⟩, ∅, Finset.univ, ?_⟩
  change (blockSubgroup ∅ ⊓ congruenceSubgroup 1 : Subgroup (SpecialLinearGroup I.{u} Z.{v})) ≠
    blockSubgroup Finset.univ ⊓ congruenceSubgroup 1
  intro h
  have h1 := (generator_mem_block (R := Z.{v}) (Finset.mem_univ a.{u}) (Finset.mem_univ b) ab).1
    1 1 dvd_rfl
  rw [← h] at h1
  have h2 := (h1.1 b (Finset.notMem_empty b)).1 a
  rw [transvection_ab, Matrix.one_apply_ne ab] at h2
  exact one_ne_zero h2

def source : Registration arena.{u, v} (type_of% @block_inf_congruence_le.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@block_inf_congruence_le.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@block_inf_congruence_le.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction.block_inf_congruence_le.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction.LevelContainment.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p x =>
    letI := p.2.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2.1
    blockSubgroup x ⊓ congruenceSubgroup p.2.2.2.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LevelContainment

namespace ParityColumn

private abbrev sig : Signature :=
  signature (Σ ι : Type u, Σ _ : Fintype ι, Σ _ : DecidableEq ι, ι → ℤ)
    (fun p => letI := p.2.1; letI := p.2.2.1; SpecialLinearGroup p.1 ℤ)
    (fun p => p.1 → ℤ)

private def actual : Realization sig.{u} :=
  realize sig (fun _ p x =>
    letI := p.2.1; letI := p.2.2.1
    x.1 *ᵥ p.2.2.2) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ p _ =>
    (0 : p.1 → ℤ)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law ρ := ∀ {ι : Type u} [i₁ : Fintype ι] [i₂ : DecidableEq ι] (S : Finset ι)
    (_ : 2 ≤ S.card)
      (H : Subgroup (SpecialLinearGroup ι ℤ))
      (_ : ∀ i ∈ S, ∀ j ∈ S, ∀ hij : i ≠ j, transvection hij (2 : ℤ) ∈ H)
      (_ : ∀ i ∈ S, ∀ j ∈ S, ∀ hij : i ≠ j, signPair hij ∈ H)
      (y : ι → ℤ) (_ : ∀ j ∉ S, y j = 0) (_ : ∃ w : ι → ℤ, w ⬝ᵥ y = 1),
      ∃ h ∈ H, h ∈ blockSubgroup S ⊓ congruenceSubgroup 2 ∧
        ρ.readout () ⟨ι, i₁, i₂, y⟩ h = fun i => y i % 2

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨g, -, -, hg⟩ := h (ι := I.{u}) Finset.univ two_le_card ⊤
    (fun _ _ _ _ _ => Subgroup.mem_top _) (fun _ _ _ _ _ => Subgroup.mem_top _) 1
    (fun j hj => absurd (Finset.mem_univ j) hj) ⟨Pi.single a 1, by simp⟩
  have h0 := congrFun hg a
  change (0 : ℤ) = 1 % 2 at h0
  exact absurd h0 (by decide)

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨I.{u}, inferInstance, inferInstance, 1⟩, 1, signPair ab, ?_⟩
  change (1 : SpecialLinearGroup I.{u} ℤ).1 *ᵥ 1 ≠
    diagonal (fun k => if k = a ∨ k = b then (-1 : ℤ) else 1) *ᵥ 1
  intro h
  have h0 := congrFun h a
  rw [mulVec_diagonal] at h0
  simp at h0

def source : Registration arena.{u} (type_of% @exists_move_to_odd_indicator.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_move_to_odd_indicator.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_move_to_odd_indicator.{u}) (Realization sig.{u}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction.exists_move_to_odd_indicator.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction.ParityColumn.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p x =>
    letI := p.2.1; letI := p.2.2.1
    x.1 *ᵥ p.2.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction
    definition := none
    coordinates := #[0, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ParityColumn

end Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction
