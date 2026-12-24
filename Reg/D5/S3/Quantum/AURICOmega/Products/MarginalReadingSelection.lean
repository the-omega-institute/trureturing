import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection
import Reg.Support.DependentFamily

/-! Source-bound audits of the selection principles for marginal readings.

The audited observations are the marginal-reading property, as a property of the reading it is
applied to; the statement `κ = productReading N` in the zero-inheritance theorem, as a function
of `κ`; the reading of a configuration against the same configuration with one cell flipped, as
a function of the reading; and the statement `κ = tensorReading N` in the zero-partner theorem, as
a function of `κ`. Each rejected law replaces the observation by a constant. The product reading
of one cell and the tensor and product readings of two cells supply the counterexamples. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.Quantum.AURICOmega.Products.TensorReadingCharacterization
open _root_.D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank
open _root_.D5.S3.Quantum.AURICOmega.Products.QuaternionProductFeatureRank
open _root_.D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-- The single-cell reading of `-1` against `1` is zero. -/
private theorem kappa_neg_one_one : quaternionModel.kappa (-1) 1 = 0 := by
  change (1 + ⟪((-1 : unitary ℍ[ℝ]) : ℍ[ℝ]), ((1 : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ) / 2 = 0
  rw [Unitary.coe_neg, inner_neg_left, OneMemClass.coe_one, real_inner_self_eq_norm_sq,
    norm_one]
  norm_num

/-- The product reading of one cell is one at the configuration of ones and itself. -/
private theorem productReading_one_one : productReading 1 1 1 = 1 := by
  simp only [productReading, Pi.one_apply, quaternionModel.kappa_self, Finset.prod_const_one]

/-! The marginal-reading property of the product reading, as a property of the reading. -/
namespace ProductMarginal

abbrev signature : Signature where
  Params := ℕ
  State N := (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ κ => IsMarginalReading κ) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ N : ℕ, r.readout () N (productReading N)

theorem rejected : ¬ arena.Law constant := fun h => h 0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, productReading 1, fun _ _ => 0, fun h => ?_⟩
  have h' : IsMarginalReading (productReading 1) =
      IsMarginalReading (N := 1) (fun _ _ => (0 : ℝ)) := h
  have hm := cast h' (isMarginalReading_productReading 1)
  have h0 := hm.marginal 0 1
  rw [quaternionModel.kappa_self] at h0
  norm_num at h0

def source_registration :
    Registration arena (type_of% @isMarginalReading_productReading) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isMarginalReading_productReading, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end ProductMarginal

def isMarginalReading_productReading_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@isMarginalReading_productReading) (Realization ProductMarginal.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection.isMarginalReading_productReading_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection.ProductMarginal.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨ProductMarginal.arena⟩
  objectArena := .source ⟨ProductMarginal.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ProductMarginal.arena ⟨ProductMarginal.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ProductMarginal.signature (fun _ _ κ => IsMarginalReading κ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The statement that a marginal reading is the product reading, as a function of the reading. -/
namespace ZeroInheritance

abbrev signature : Signature where
  Params := ℕ
  State N := (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N κ => κ = productReading N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (_hN : 1 ≤ N)
    {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ} (_hκ : IsMarginalReading κ),
    List.TFAE [
      ∀ (a : Fin N) (x y : Fin N → unitary ℍ[ℝ]),
        quaternionModel.kappa (x a) (y a) = 0 → κ x y = 0,
      ∀ A : Finset (Fin N), 2 ≤ A.card → κ 1 (signFlip A) = 0,
      r.readout () N κ]

/-- The tensor reading of two cells reads one at the flip of both cells. -/
private theorem tensorReading_two_flip_univ :
    tensorReading 2 1 (signFlip Finset.univ) = 1 := by
  simp only [tensorReading, Fin.prod_univ_two, Pi.one_apply, signFlip, Finset.mem_univ,
    ite_true, Unitary.coe_neg, OneMemClass.coe_one, inner_neg_right,
    real_inner_self_eq_norm_sq, norm_one]
  norm_num

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h12 : 1 ≤ 2 := by norm_num
  have ht := (tfae_tensorReading h12 (tensorReading 2)).out 3 2
  have hm : IsMarginalReading (tensorReading 2) := (ht.1 rfl).1
  have hl := (h h12 hm).out 3 2
  have h2 := hl.1 trivial Finset.univ (by simp)
  rw [tensorReading_two_flip_univ] at h2
  norm_num at h2

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, productReading 1, fun _ _ => 0, fun h => ?_⟩
  have h' : (productReading 1 = productReading 1) =
      ((fun _ _ => (0 : ℝ)) = productReading 1) := h
  have h0 := congrFun (congrFun (cast h' rfl) 1) 1
  rw [productReading_one_one] at h0
  norm_num at h0

def source_registration : Registration arena (type_of% @tfae_zeroInheritance) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tfae_zeroInheritance, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end ZeroInheritance

def tfae_zeroInheritance_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@tfae_zeroInheritance) (Realization ZeroInheritance.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection.tfae_zeroInheritance_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection.ZeroInheritance.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨ZeroInheritance.arena⟩
  objectArena := .source ⟨ZeroInheritance.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ZeroInheritance.arena ⟨ZeroInheritance.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ZeroInheritance.signature (fun _ N κ => κ = productReading N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The reading of a configuration against the same configuration with one cell flipped, as a
function of the reading. -/
namespace ZeroPartnerValue

/-- The number of cells, the configuration and the flipped cell. -/
abbrev Params := Σ N : ℕ, Σ _ : Fin N → unitary ℍ[ℝ], Fin N

abbrev signature : Signature where
  Params := Params
  State p := (Fin p.1 → unitary ℍ[ℝ]) → (Fin p.1 → unitary ℍ[ℝ]) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p κ => κ p.2.1 (p.2.1 * signFlip {p.2.2})) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ},
    IsMarginalReading κ → ∀ (x : Fin N → unitary ℍ[ℝ]) (a : Fin N),
      r.readout () ⟨N, x, a⟩ κ = 0

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (1 : ℝ) = 0 := h (isMarginalReading_productReading 1) 1 0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, 1, 0⟩, productReading 1, fun _ _ => 1, fun h => ?_⟩
  have h' : productReading 1 1 (1 * signFlip {0}) = 1 := h
  rw [eq_zero_mul_signFlip_singleton (isMarginalReading_productReading 1)] at h'
  norm_num at h'

def source_registration :
    Registration arena (type_of% @eq_zero_mul_signFlip_singleton) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eq_zero_mul_signFlip_singleton, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end ZeroPartnerValue

def eq_zero_mul_signFlip_singleton_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@eq_zero_mul_signFlip_singleton) (Realization ZeroPartnerValue.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection.eq_zero_mul_signFlip_singleton_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection.ZeroPartnerValue.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨ZeroPartnerValue.arena⟩
  objectArena := .source ⟨ZeroPartnerValue.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ZeroPartnerValue.arena ⟨ZeroPartnerValue.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ZeroPartnerValue.signature (fun _ p κ => κ p.2.1 (p.2.1 * signFlip {p.2.2})) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The statement that a marginal reading is the tensor reading, as a function of the reading. -/
namespace ZeroPartner

abbrev signature : Signature where
  Params := ℕ
  State N := (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N κ => κ = tensorReading N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (_hN : 1 ≤ N)
    {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ} (_hκ : IsMarginalReading κ),
    List.TFAE [
      ∀ x y y' : Fin N → unitary ℍ[ℝ], κ x y = 0 → κ x y' = 0 → κ y y' = 1,
      ∀ y y' : Fin N → unitary ℍ[ℝ], κ 1 y = 0 → κ 1 y' = 0 → κ y y' = 1,
      ∃ a : Fin N, ∀ b : Fin N, κ (signFlip {a}) (signFlip {b}) = 1,
      r.readout () N κ]

/-- Under the product reading of two cells, the flip of one cell reads zero against the flip of
the other cell. -/
private theorem productReading_two_flip (a : Fin 2) :
    productReading 2 (signFlip {a}) (signFlip {a + 1}) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
  have ha : a ≠ a + 1 := by fin_cases a <;> decide
  simp only [signFlip, Finset.mem_singleton, ite_true, ha, ite_false, kappa_neg_one_one]

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h12 : 1 ≤ 2 := by norm_num
  have hl := (h h12 (isMarginalReading_productReading 2)).out 4 3
  obtain ⟨a, ha⟩ := hl.1 trivial
  have h1 := ha (a + 1)
  rw [productReading_two_flip] at h1
  norm_num at h1

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, tensorReading 1, fun _ _ => 0, fun h => ?_⟩
  have h' : (tensorReading 1 = tensorReading 1) = ((fun _ _ => (0 : ℝ)) = tensorReading 1) := h
  have h0 := congrFun (congrFun (cast h' rfl) 1) 1
  simp only [tensorReading, Pi.one_apply, OneMemClass.coe_one, real_inner_self_eq_norm_sq,
    norm_one, Finset.prod_const, one_pow] at h0
  norm_num at h0

def source_registration : Registration arena (type_of% @tfae_zeroPartner) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tfae_zeroPartner, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end ZeroPartner

def tfae_zeroPartner_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@tfae_zeroPartner) (Realization ZeroPartner.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection.tfae_zeroPartner_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection.ZeroPartner.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨ZeroPartner.arena⟩
  objectArena := .source ⟨ZeroPartner.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ZeroPartner.arena ⟨ZeroPartner.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ZeroPartner.signature (fun _ N κ => κ = tensorReading N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection
