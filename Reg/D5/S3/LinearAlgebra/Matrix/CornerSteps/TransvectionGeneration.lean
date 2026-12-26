import D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registrations for primitive vectors, transvections and reduction modulo an integer. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration

open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction
open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration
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

private theorem bijective_algebraMap : Function.Bijective (algebraMap ℤ Z.{v}) := by
  have h : ∀ z : ℤ, (algebraMap ℤ Z.{v} z).down = z := fun z => by simp
  exact ⟨fun x y e => by rw [← h x, ← h y, e], fun y => ⟨y.down, ULift.down_injective (h _)⟩⟩

private instance : IsLocalization.Away (1 : ℤ) Z.{v} :=
  IsLocalization.away_of_isUnit_of_bijective _ isUnit_one bijective_algebraMap

private theorem bot_ne_top_sl : (⊥ : Subgroup (SpecialLinearGroup I.{u} Z.{v})) ≠ ⊤ := by
  intro h
  have h2 := congrArg (fun g => g.1 a b)
    (Subgroup.mem_bot.1 (h ▸ Subgroup.mem_top (transvection ab.{u} (1 : Z.{v}))))
  change (transvection ab.{u} (1 : Z.{v})).1 a b = (1 : Matrix I.{u} I.{u} Z.{v}) a b at h2
  rw [transvection_ab, Matrix.one_apply_ne ab] at h2
  exact one_ne_zero h2

private theorem level_ne :
    (⊥ : Subgroup (SpecialLinearGroup I.{u} ℤ)) ≠ congruenceSubgroup ((1 : ℕ) : ℤ) := by
  intro h
  have h1 : transvection ab.{u} (1 : ℤ) ∈ congruenceSubgroup ((1 : ℕ) : ℤ) := fun i j => by simp
  rw [← h] at h1
  have h2 := congrArg (fun g => g.1 a b) (Subgroup.mem_bot.1 h1)
  change (transvection ab.{u} (1 : ℤ)).1 a b = (1 : Matrix I.{u} I.{u} ℤ) a b at h2
  rw [SpecialLinearGroup.transvection_coe, Matrix.add_apply, Matrix.one_apply_ne ab,
    Matrix.single_apply_same, zero_add] at h2
  exact one_ne_zero h2

namespace Content

private abbrev sig : Signature :=
  signature (Σ ι : Type u, Σ _ : Fintype ι, ι → ℤ)
    (fun p => p.1 → ℤ)
    (fun _ => ℤ)

private def actual : Realization sig.{u} :=
  realize sig (fun _ p x =>
    letI := p.2.1; x ⬝ᵥ p.2.2) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ =>
    0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law ρ := ∀ {ι : Type u} [i₁ : Fintype ι] [Nonempty ι] (y : ι → ℤ),
      ∃ (d : ℤ) (x : ι → ℤ), y = d • x ∧ ∃ w : ι → ℤ, ρ.readout () ⟨ι, i₁, x⟩ w = 1

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have : Nonempty I.{u} := ⟨a⟩
  obtain ⟨_, _, -, w, hw⟩ := h (ι := I.{u}) 0
  exact zero_ne_one hw

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨I.{u}, inferInstance, 1⟩, 0, Pi.single a 1, ?_⟩
  change (0 : I.{u} → ℤ) ⬝ᵥ 1 ≠ Pi.single a 1 ⬝ᵥ 1
  simp

def source : Registration arena.{u} (type_of% @exists_smul_primitive.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_smul_primitive.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_smul_primitive.{u}) (Realization sig.{u}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration.exists_smul_primitive.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration.Content.source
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
    letI := p.2.1; x ⬝ᵥ p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "arg",
          "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Content

namespace PrimitiveLift

private abbrev sig : Signature :=
  signature (Σ ι : Type u, Σ _ : ι → ℤ, ι → ℤ)
    (fun p => p.1)
    (fun _ => ℤ)

private def actual : Realization sig.{u} :=
  realize sig (fun _ p x =>
    p.2.2 x - p.2.1 x) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ =>
    1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law ρ := ∀ {ι : Type u} [Fintype ι] (S : Finset ι) (_ : 2 ≤ S.card) (q : ℤ)
    (y : ι → ℤ)
      (_ : ∀ j ∉ S, y j = 0) (_ : ∃ (w : ι → ℤ) (t : ℤ), w ⬝ᵥ y + t * q = 1),
      ∃ x : ι → ℤ, (∀ j ∉ S, x j = 0) ∧ (∀ i, q ∣ ρ.readout () ⟨ι, y, x⟩ i) ∧
        ∃ w : ι → ℤ, w ⬝ᵥ x = 1

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨_, -, hx, -⟩ := h (ι := I.{u}) Finset.univ two_le_card 2 1
    (fun j hj => absurd (Finset.mem_univ j) hj) ⟨Pi.single a 1, 0, by simp⟩
  have h0 : (2 : ℤ) ∣ 1 := hx a
  exact absurd h0 (by decide)

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨I.{u}, 0, Pi.single a 1⟩, a, b, ?_⟩
  change (Pi.single a 1 : I.{u} → ℤ) a - 0 ≠ (Pi.single a 1 : I.{u} → ℤ) b - 0
  rw [Pi.single_eq_same, Pi.single_eq_of_ne ab.symm]
  decide

def source : Registration arena.{u} (type_of% @exists_primitive_congr.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_primitive_congr.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_primitive_congr.{u}) (Realization sig.{u}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration.exists_primitive_congr.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration.PrimitiveLift.source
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
    p.2.2 x - p.2.1 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration
    definition := none
    coordinates := #[0, 5, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "body",
          "arg", "fn", "arg", "body", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PrimitiveLift

namespace Generation

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ ι : Type u, Σ _ : Fintype ι, Σ _ : DecidableEq ι, Σ R : Type v, CommRing R)
    (fun p => letI := p.2.1; letI := p.2.2.1; letI := p.2.2.2.2
      Set (SpecialLinearGroup p.1 p.2.2.2.1))
    (fun p => letI := p.2.1; letI := p.2.2.1; letI := p.2.2.2.2
      Subgroup (SpecialLinearGroup p.1 p.2.2.2.1))

private def actual : Realization sig.{u, v} :=
  realize sig (fun _ p x =>
    letI := p.2.1; letI := p.2.2.1; letI := p.2.2.2.2
    Subgroup.closure x) (fun e => nomatch e)

private def rejected : Realization sig.{u, v} :=
  realize sig (fun _ p _ =>
    letI := p.2.1; letI := p.2.2.1; letI := p.2.2.2.2
    ⊥) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law ρ := ∀ {ι : Type u} [i₁ : Fintype ι] [i₂ : DecidableEq ι] (a : ℤ) (R : Type v)
      [i₃ : CommRing R] [IsLocalization.Away a R],
      ρ.readout () ⟨ι, i₁, i₂, R, i₃⟩ {g : SpecialLinearGroup ι R |
        ∃ (i j : ι) (hij : i ≠ j) (r : R), g = transvection hij r} = ⊤

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  exact bot_ne_top_sl.{u, v} (h (ι := I.{u}) 1 Z.{v})

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨I.{u}, inferInstance, inferInstance, Z.{v}, inferInstance⟩, ∅, Set.univ, ?_⟩
  change Subgroup.closure (∅ : Set (SpecialLinearGroup I.{u} Z.{v})) ≠ Subgroup.closure Set.univ
  rw [Subgroup.closure_empty, Subgroup.closure_univ]
  exact bot_ne_top_sl

def source : Registration arena.{u, v} (type_of% @closure_transvection_eq_top.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@closure_transvection_eq_top.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@closure_transvection_eq_top.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration.closure_transvection_eq_top.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration.Generation.source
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
    letI := p.2.1; letI := p.2.2.1; letI := p.2.2.2.2
    Subgroup.closure x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Generation

namespace ReductionKernel

private abbrev sig : Signature :=
  signature (Σ ι : Type u, Σ _ : Fintype ι, DecidableEq ι)
    (fun _ => ℕ)
    (fun p => letI := p.2.1; letI := p.2.2; Subgroup (SpecialLinearGroup p.1 ℤ))

private def actual : Realization sig.{u} :=
  realize sig (fun _ p x =>
    letI := p.2.1; letI := p.2.2; congruenceSubgroup (x : ℤ)) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ p _ =>
    letI := p.2.1; letI := p.2.2; ⊥) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law ρ := ∀ {ι : Type u} [i₁ : Fintype ι] [i₂ : DecidableEq ι] (q : ℕ),
      Function.Surjective (reduction (ι := ι) q) ∧
        (reduction (ι := ι) q).ker = ρ.readout () ⟨ι, i₁, i₂⟩ q

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h0 := (h (ι := I.{u}) 1).2
  change _ = (⊥ : Subgroup (SpecialLinearGroup I.{u} ℤ)) at h0
  rw [(reduction_surjective_and_ker 1).2] at h0
  exact level_ne.{u} h0.symm

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨I.{u}, inferInstance, inferInstance⟩, 0, 1, ?_⟩
  change (congruenceSubgroup ((0 : ℕ) : ℤ) : Subgroup (SpecialLinearGroup I.{u} ℤ)) ≠
    congruenceSubgroup ((1 : ℕ) : ℤ)
  have h0 : (congruenceSubgroup ((0 : ℕ) : ℤ) : Subgroup (SpecialLinearGroup I.{u} ℤ)) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    refine Subgroup.mem_bot.2 (Subtype.ext (Matrix.ext fun i j => ?_))
    exact sub_eq_zero.1 (zero_dvd_iff.1 (by simpa using hg i j))
  rw [h0]
  exact level_ne

def source : Registration arena.{u} (type_of% @reduction_surjective_and_ker.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reduction_surjective_and_ker.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reduction_surjective_and_ker.{u}) (Realization sig.{u}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration.reduction_surjective_and_ker.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration.ReductionKernel.source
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
    letI := p.2.1; letI := p.2.2; congruenceSubgroup (x : ℤ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReductionKernel

namespace LevelTwoContainment

private abbrev sig : Signature :=
  signature (Σ ι : Type u, Σ _ : Fintype ι, Σ _ : DecidableEq ι, Σ R : Type v, CommRing R)
    (fun p => Finset p.1)
    (fun p => letI := p.2.1; letI := p.2.2.1; letI := p.2.2.2.2
      Subgroup (SpecialLinearGroup p.1 p.2.2.2.1))

private def actual : Realization sig.{u, v} :=
  realize sig (fun _ p x =>
    letI := p.2.1; letI := p.2.2.1; letI := p.2.2.2.2
    blockSubgroup x ⊓ congruenceSubgroup 2) (fun e => nomatch e)

private def rejected : Realization sig.{u, v} :=
  realize sig (fun _ p _ =>
    letI := p.2.1; letI := p.2.2.1; letI := p.2.2.2.2
    ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v}
  Law ρ := ∀ {ι : Type u} [i₁ : Fintype ι] [i₂ : DecidableEq ι] {R : Type v}
    [i₃ : CommRing R]
      (b : ℤ) [IsLocalization.Away b R]
      (S : Finset ι) (H : Subgroup (SpecialLinearGroup ι R))
      (_ : ∀ i ∈ S, ∀ j ∈ S, ∀ hij : i ≠ j, ∀ r : R, transvection hij (2 * r) ∈ H)
      (_ : ∀ i ∈ S, ∀ j ∈ S, ∀ hij : i ≠ j, signPair hij ∈ H),
      ρ.readout () ⟨ι, i₁, i₂, R, i₃⟩ S ≤ H

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h0 := h (ι := I.{u}) (R := Z.{v}) 1 ∅ ⊥
    (fun i hi => absurd hi (Finset.notMem_empty i)) (fun i hi => absurd hi (Finset.notMem_empty i))
  have h1 := Subgroup.mem_bot.1 (h0 (Subgroup.mem_top (transvection ab.{u} (1 : Z.{v}))))
  have h2 := congrArg (fun g => g.1 a b) h1
  change (transvection ab.{u} (1 : Z.{v})).1 a b = (1 : Matrix I.{u} I.{u} Z.{v}) a b at h2
  rw [transvection_ab, Matrix.one_apply_ne ab] at h2
  exact one_ne_zero h2

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨I.{u}, inferInstance, inferInstance, Z.{v}, inferInstance⟩, ∅, Finset.univ, ?_⟩
  change (blockSubgroup ∅ ⊓ congruenceSubgroup 2 : Subgroup (SpecialLinearGroup I.{u} Z.{v})) ≠
    blockSubgroup Finset.univ ⊓ congruenceSubgroup 2
  intro h
  have h1 := (generator_mem_block (R := Z.{v}) (Finset.mem_univ a.{u}) (Finset.mem_univ b) ab).1
    2 2 dvd_rfl
  rw [← h] at h1
  have h2 := (h1.1 b (Finset.notMem_empty b)).1 a
  rw [transvection_ab, Matrix.one_apply_ne ab] at h2
  have h3 : (2 : ℤ) = 0 := congrArg ULift.down h2
  exact absurd h3 (by decide)

def source : Registration arena.{u, v} (type_of% @block_inf_congruence_two_le.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@block_inf_congruence_two_le.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@block_inf_congruence_two_le.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration.block_inf_congruence_two_le.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration.LevelTwoContainment.source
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
    letI := p.2.1; letI := p.2.2.1; letI := p.2.2.2.2
    blockSubgroup x ⊓ congruenceSubgroup 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LevelTwoContainment

end Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration
