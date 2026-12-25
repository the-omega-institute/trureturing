import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingRange
import Reg.Support.DependentFamily

/-! Source-bound audit of the set of values of a marginal reading.

The audited observation is the least flip value, as a function of the reading, which is the
lower end of the interval of values. The rejected law replaces the observation by the constant
one. The single-cell reading of one cell is a marginal reading and supplies the counterexample:
it takes the value zero at the pair `1` and `-1`, which lies outside the interval from one to
one. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRange

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRange
open _root_.D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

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
  realize signature (fun _ _ _ => (1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N →
    ∀ {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ}, IsMarginalReading κ →
    (Set.range fun p : (Fin N → unitary ℍ[ℝ]) × (Fin N → unitary ℍ[ℝ]) => κ p.1 p.2) =
      Set.Icc (r.readout () N κ) 1

theorem rejected : ¬ arena.Law constant := by
  intro h
  have hmem : quaternionModel.kappa 1 (-1) ∈ Set.Icc ((1 : ℝ)) 1 := by
    have h0 := h le_rfl isMarginalReading_cell
    change _ = Set.Icc (1 : ℝ) 1 at h0
    rw [← h0]
    exact ⟨(1, -1), rfl⟩
  rw [Set.Icc_self, Set.mem_singleton_iff] at hmem
  exact kappa_one_neg_one_ne (hmem.trans (quaternionModel.kappa_self 1).symm)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨0, fun _ _ => 0, fun _ _ => 1, fun h => ?_⟩
  have h' : (Finset.univ.inf' Finset.univ_nonempty fun _ : Finset (Fin 0) => (0 : ℝ)) =
      Finset.univ.inf' Finset.univ_nonempty fun _ : Finset (Fin 0) => (1 : ℝ) := h
  rw [Finset.inf'_const, Finset.inf'_const] at h'
  norm_num at h'

def source_registration : Registration arena (type_of% @IsMarginalReading.range_eq_Icc) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@IsMarginalReading.range_eq_Icc, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end LeastFlip

def IsMarginalReading.range_eq_Icc_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IsMarginalReading.range_eq_Icc) (Realization LeastFlip.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRange.IsMarginalReading.range_eq_Icc_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRange.LeastFlip.source_registration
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
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingRange
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRange
