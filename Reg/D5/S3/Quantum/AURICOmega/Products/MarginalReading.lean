import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReading
import Reg.Support.DependentFamily

/-! Source-bound audits of the marginal readings of several unit-quaternion cells.

The audited observations are the Gram form of a kernel indexed by a finite type, as a function
of its coefficients; the reading of two configurations that differ in one cell, as a function of
the second value in that cell; the flip mixture of a marginal reading, as a function of the
second configuration; and the least flip value, as a function of the reading. Each rejected law
replaces the observation by a constant. The constant one reading of zero cells and the
single-cell reading of one cell are marginal readings and supply the counterexamples for the
last three; the zero kernel on a one-point type supplies the one for the Gram form.The last
registration audits the reading of two configurations, as a function of the second one, in the
statement that a marginal reading is symmetric; the constant zero is rejected at the constant one
reading of zero cells. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReading

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

universe u v

/-- The constant reading one of zero cells is a marginal reading. -/
private theorem isMarginalReading_one :
    IsMarginalReading (N := 0) fun _ _ => (1 : ℝ) where
  translate _ _ _ _ := rfl
  gram n p c := by
    simp only [mul_one]
    rw [← Finset.sum_mul_sum]
    exact mul_self_nonneg _
  marginal a := a.elim0

/-- The single-cell reading of the only cell is a marginal reading of one cell. -/
private theorem isMarginalReading_cell :
    IsMarginalReading (N := 1) fun x y => quaternionModel.kappa (x 0) (y 0) where
  translate g h x y := by
    have h1 : quaternionModel.kappa (g 0 * x 0 * 1⁻¹ * h 0) (g 0 * y 0 * 1⁻¹ * h 0) =
        quaternionModel.kappa (g 0 * x 0) (g 0 * y 0) := quaternionModel.kappa_tri_right _ _ _ _
    have h2 : quaternionModel.kappa (g 0 * 1⁻¹ * x 0) (g 0 * 1⁻¹ * y 0) =
        quaternionModel.kappa (x 0) (y 0) := quaternionModel.kappa_tri_left _ _ _ _
    simp only [inv_one, mul_one] at h1 h2
    simp only [Pi.mul_apply]
    rw [h1, h2]
  gram n p c := quaternionModel.kappa_gram_nonneg n (fun i => p i 0) c
  marginal a v := by
    rw [Subsingleton.elim a 0, Pi.mulSingle_eq_same, Pi.one_apply]

/-- The single-cell reading of `1` and `-1` is not one. -/
private theorem kappa_one_neg_one_ne :
    quaternionModel.kappa 1 (-1) ≠ quaternionModel.kappa 1 1 := fun h => by
  rw [quaternionModel.kappa_self] at h
  have h' := congrArg (fun z : unitary ℍ[ℝ] => (z : ℍ[ℝ]).re)
    ((quaternionModel.kappa_eq_one_iff 1 (-1)).1 h)
  simp only [Unitary.coe_neg, OneMemClass.coe_one, Quaternion.re_neg, Quaternion.re_one] at h'
  norm_num at h'

/-! The reading of two configurations that differ in one cell, as a function of the second
value in that cell. -/
namespace MarginalUpdate

abbrev signature : Signature where
  Params := unitary ℍ[ℝ]
  State _ := unitary ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ u v => quaternionModel.kappa u v) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ},
    IsMarginalReading κ → ∀ (a : Fin N) (x : Fin N → unitary ℍ[ℝ]) (u v : unitary ℍ[ℝ]),
      κ (Function.update x a u) (Function.update x a v) = r.readout () u v

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := (isMarginalReading_cell.marginal_update 0 1 1 1).symm.trans
    (h isMarginalReading_cell 0 1 1 1)
  rw [quaternionModel.kappa_self] at h0
  norm_num [constant, realize] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, -1, 1, kappa_one_neg_one_ne⟩

def source_registration :
    Registration arena (type_of% @IsMarginalReading.marginal_update) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@IsMarginalReading.marginal_update, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end MarginalUpdate

def IsMarginalReading.marginal_update_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IsMarginalReading.marginal_update) (Realization MarginalUpdate.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReading.IsMarginalReading.marginal_update_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReading.MarginalUpdate.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨MarginalUpdate.arena⟩
  objectArena := .source ⟨MarginalUpdate.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source MarginalUpdate.arena ⟨MarginalUpdate.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize MarginalUpdate.signature (fun _ u v => quaternionModel.kappa u v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReading
    definition := none
    coordinates := #[5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The Gram form of a kernel indexed by a finite type, as a function of its coefficients. -/
namespace GramForm

set_option linter.checkUnivs false in
/-- The point type, the index type with its finiteness, the kernel and the points. -/
abbrev Params :=
  Σ X : Type u, Σ ι : Type v, Σ _ : Fintype ι, Σ _ : X → X → ℝ, ι → X

abbrev signature : Signature where
  Params := Params.{u, v}
  State p := p.2.1 → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u, v} :=
  realize signature (fun _ p c =>
    @Finset.sum p.2.1 ℝ _ (@Finset.univ p.2.1 p.2.2.1) fun i =>
      @Finset.sum p.2.1 ℝ _ (@Finset.univ p.2.1 p.2.2.1) fun j =>
        c i * c j * p.2.2.2.1 (p.2.2.2.2 i) (p.2.2.2.2 j)) (fun e => nomatch e)

def constant : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => (-1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u, v}
  Law r := ∀ {X : Type u} {ι : Type v} [inst : Fintype ι] {K : X → X → ℝ},
    (∀ (n : ℕ) (p : Fin n → X) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * K (p i) (p j)) →
    ∀ (p : ι → X) (c : ι → ℝ), 0 ≤ r.readout () ⟨X, ι, inst, K, p⟩ c

theorem rejected : ¬ arena.{u, v}.Law constant := by
  intro h
  have h0 : (0 : ℝ) ≤ -1 :=
    h (X := PUnit.{u + 1}) (ι := PUnit.{v + 1}) (K := fun _ _ => 0)
      (fun n p c => by simp) (fun _ => PUnit.unit) (fun _ => 0)
  norm_num at h0

theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro i
  cases i
  refine ⟨⟨PUnit.{u + 1}, PUnit.{v + 1}, inferInstance, fun _ _ => 1, fun _ => PUnit.unit⟩,
    fun _ => 0, fun _ => 1, fun h => ?_⟩
  have h' : (∑ _i : PUnit.{v + 1}, ∑ _j : PUnit.{v + 1}, (0 : ℝ) * 0 * 1) =
      ∑ _i : PUnit.{v + 1}, ∑ _j : PUnit.{v + 1}, (1 : ℝ) * 1 * 1 := h
  simp at h'

def source_registration :
    Registration arena.{u, v} (type_of% @gram_nonneg_of_fintype.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@gram_nonneg_of_fintype.{u, v}, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end GramForm

def gram_nonneg_of_fintype_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@gram_nonneg_of_fintype.{u, v}) (Realization GramForm.signature.{u, v}) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReading.gram_nonneg_of_fintype_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReading.GramForm.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨GramForm.arena.{u, v}⟩
  objectArena := .source ⟨GramForm.arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source GramForm.arena.{u, v} ⟨GramForm.source_registration.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize GramForm.signature.{u, v} (fun _ p c =>
    @Finset.sum p.2.1 ℝ _ (@Finset.univ p.2.1 p.2.2.1) fun i =>
      @Finset.sum p.2.1 ℝ _ (@Finset.univ p.2.1 p.2.2.1) fun j =>
        c i * c j * p.2.2.2.1 (p.2.2.2.2 i) (p.2.2.2.2 j)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReading
    definition := none
    coordinates := #[0, 1, 3, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The flip mixture of a marginal reading, as a function of the second configuration. -/
namespace FlipMixture

abbrev signature : Signature where
  Params := Σ N : ℕ, Σ _ : ((Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ), Fin N → unitary ℍ[ℝ]
  State p := Fin p.1 → unitary ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p y => ∑ A : Finset (Fin p.1), p.2.1 1 (signFlip A) *
    ∏ a, if a ∈ A then 1 - quaternionModel.kappa (p.2.2 a) (y a)
      else quaternionModel.kappa (p.2.2 a) (y a)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ},
    IsMarginalReading κ → ∀ (x y : Fin N → unitary ℍ[ℝ]), κ x y = r.readout () ⟨N, κ, x⟩ y

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (1 : ℝ) = 0 := h isMarginalReading_one 1 1
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, fun x y => quaternionModel.kappa (x 0) (y 0), 1⟩, fun _ => -1, fun _ => 1, fun h => ?_⟩
  exact kappa_one_neg_one_ne (((isMarginalReading_cell.eq_sum_flip 1 fun _ => -1).trans h).trans
    (isMarginalReading_cell.eq_sum_flip 1 fun _ => 1).symm)

def source_registration : Registration arena (type_of% @IsMarginalReading.eq_sum_flip) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@IsMarginalReading.eq_sum_flip, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end FlipMixture

def IsMarginalReading.eq_sum_flip_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IsMarginalReading.eq_sum_flip) (Realization FlipMixture.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReading.IsMarginalReading.eq_sum_flip_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReading.FlipMixture.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨FlipMixture.arena⟩
  objectArena := .source ⟨FlipMixture.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FlipMixture.arena ⟨FlipMixture.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FlipMixture.signature (fun _ p y => ∑ A : Finset (Fin p.1), p.2.1 1 (signFlip A) *
    ∏ a, if a ∈ A then 1 - quaternionModel.kappa (p.2.2 a) (y a)
      else quaternionModel.kappa (p.2.2 a) (y a)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReading
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }


/-! The least flip value of a marginal reading, as a function of the reading. -/
namespace LeastFlip

abbrev signature : Signature where
  Params := ℕ
  State N := (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N κ =>
    Finset.univ.inf' Finset.univ_nonempty fun A : Finset (Fin N) => κ 1 (signFlip A))
    (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ},
    IsMarginalReading κ →
    IsLeast (Set.range fun p : (Fin N → unitary ℍ[ℝ]) × (Fin N → unitary ℍ[ℝ]) => κ p.1 p.2)
      (r.readout () N κ)

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨p, hp⟩ := (h isMarginalReading_one).1
  have h0 : (1 : ℝ) = 0 := hp
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨0, fun _ _ => 0, fun _ _ => 1, fun h => ?_⟩
  have h' : (Finset.univ.inf' Finset.univ_nonempty fun _ : Finset (Fin 0) => (0 : ℝ)) =
      Finset.univ.inf' Finset.univ_nonempty fun _ : Finset (Fin 0) => (1 : ℝ) := h
  rw [Finset.inf'_const, Finset.inf'_const] at h'
  norm_num at h'

def source_registration : Registration arena (type_of% @IsMarginalReading.isLeast) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@IsMarginalReading.isLeast, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end LeastFlip

def IsMarginalReading.isLeast_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IsMarginalReading.isLeast) (Realization LeastFlip.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReading.IsMarginalReading.isLeast_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReading.LeastFlip.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨LeastFlip.arena⟩
  objectArena := .source ⟨LeastFlip.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source LeastFlip.arena ⟨LeastFlip.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize LeastFlip.signature (fun _ N κ =>
    Finset.univ.inf' Finset.univ_nonempty fun A : Finset (Fin N) => κ 1 (signFlip A))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReading
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The reading of two configurations, as a function of the second one. -/
namespace Symmetry

abbrev signature : Signature where
  Params := Σ N : ℕ, Σ _ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ,
    (Fin N → unitary ℍ[ℝ])
  State p := Fin p.1 → unitary ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p y => p.2.1 p.2.2 y) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ},
    IsMarginalReading κ → ∀ x y : Fin N → unitary ℍ[ℝ], r.readout () ⟨N, κ, x⟩ y = κ y x

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (0 : ℝ) = 1 := h isMarginalReading_one 1 1
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨⟨1, fun x y => quaternionModel.kappa (x 0) (y 0), 1⟩, -1, 1, kappa_one_neg_one_ne⟩

def source_registration : Registration arena (type_of% @IsMarginalReading.symm) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@IsMarginalReading.symm, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Symmetry

def IsMarginalReading.symm_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IsMarginalReading.symm) (Realization Symmetry.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReading.IsMarginalReading.symm_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReading.Symmetry.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Symmetry.arena⟩
  objectArena := .source ⟨Symmetry.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Symmetry.arena ⟨Symmetry.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Symmetry.signature
    (fun _ p y => p.2.1 p.2.2 y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReading
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReading
