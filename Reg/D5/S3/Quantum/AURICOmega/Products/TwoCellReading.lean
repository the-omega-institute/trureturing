import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.TwoCellReading
import Reg.Support.DependentFamily

/-! Source-bound audits of the joint reading of two unit-quaternion cells.

The audited observations are the coefficient `(1 - ε) / 4` of `n₁ + n₂` in the expansion of the
reading, the least value `min 0 ε`, the zero partners obtained by flipping one cell, the
configuration with reading one, the joint flip that also reads one at `ε = 1`, and the second
argument of the self, symmetry and flip identities. Each rejected law replaces the observation
by a constant. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReading

open _root_.D5.S3.Quantum.AURICOmega.Products.TwoCellReading
open _root_.D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-- The unit quaternions `-1` and `1` are different. -/
private theorem neg_one_ne_one : (-1 : unitary ℍ[ℝ]) ≠ 1 := fun h => by
  have h' := congrArg (fun z : unitary ℍ[ℝ] => (z : ℍ[ℝ]).re) h
  simp only [Unitary.coe_neg, OneMemClass.coe_one, Quaternion.re_neg, Quaternion.re_one] at h'
  norm_num at h'

/-- The overlap of the unit quaternion `1` with itself is one. -/
private theorem inner_one_one : ⟪((1 : unitary ℍ[ℝ]) : ℍ[ℝ]), ((1 : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ = 1 := by
  rw [OneMemClass.coe_one, real_inner_self_eq_norm_sq, norm_one]
  norm_num

/-! The coefficient of `n₁ + n₂` in the expansion of the reading. -/
namespace Coefficient

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ ε => (1 - ε) / 4) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (ε : ℝ) (x y : unitary ℍ[ℝ] × unitary ℍ[ℝ]),
    reading ε x y = (1 + ε) / 4 +
      r.readout () () ε * (⟪(x.1 : ℍ[ℝ]), (y.1 : ℍ[ℝ])⟫_ℝ + ⟪(x.2 : ℍ[ℝ]), (y.2 : ℍ[ℝ])⟫_ℝ) +
      (1 + ε) / 4 * (⟪(x.1 : ℍ[ℝ]), (y.1 : ℍ[ℝ])⟫_ℝ * ⟪(x.2 : ℍ[ℝ]), (y.2 : ℍ[ℝ])⟫_ℝ)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h1 : reading 0 ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) (1, 1) = (1 + 0) / 4 +
      0 * (⟪((1 : unitary ℍ[ℝ]) : ℍ[ℝ]), ((1 : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ + ⟪((1 : unitary ℍ[ℝ]) : ℍ[ℝ]), ((1 : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ) +
      (1 + 0) / 4 * (⟪((1 : unitary ℍ[ℝ]) : ℍ[ℝ]), ((1 : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ *
        ⟪((1 : unitary ℍ[ℝ]) : ℍ[ℝ]), ((1 : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ) := h 0 (1, 1) (1, 1)
  have h2 : reading 0 ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) (1, 1) = (1 + 0) / 4 +
      (1 - 0) / 4 * (⟪((1 : unitary ℍ[ℝ]) : ℍ[ℝ]), ((1 : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ + ⟪((1 : unitary ℍ[ℝ]) : ℍ[ℝ]), ((1 : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ) +
      (1 + 0) / 4 * (⟪((1 : unitary ℍ[ℝ]) : ℍ[ℝ]), ((1 : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ *
        ⟪((1 : unitary ℍ[ℝ]) : ℍ[ℝ]), ((1 : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ) := reading_eq_inner 0 (1, 1) (1, 1)
  rw [inner_one_one] at h1 h2
  linarith

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 0, 1, ?_⟩
  change ((1 : ℝ) - 0) / 4 ≠ (1 - 1) / 4
  norm_num

def source_registration : Registration arena (type_of% @reading_eq_inner) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reading_eq_inner, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Coefficient

def reading_eq_inner_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@reading_eq_inner) (Realization Coefficient.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReading.reading_eq_inner_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReading.Coefficient.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Coefficient.arena⟩
  objectArena := .source ⟨Coefficient.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Coefficient.arena ⟨Coefficient.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Coefficient.signature (fun _ _ ε => (1 - ε) / 4) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.TwoCellReading
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The least value of the reading. -/
namespace Minimum

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ ε => min 0 ε) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ ε : ℝ, IsLeast
    (Set.range fun p : (unitary ℍ[ℝ] × unitary ℍ[ℝ]) × (unitary ℍ[ℝ] × unitary ℍ[ℝ]) => reading ε p.1 p.2) (r.readout () () ε)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have heq := (reading_isLeast 0).unique (h 0)
  exact (by norm_num : (min 0 0 : ℝ) ≠ 1) heq

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 0, -1, ?_⟩
  change (min 0 0 : ℝ) ≠ min 0 (-1)
  norm_num

def source_registration : Registration arena (type_of% @reading_isLeast) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reading_isLeast, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Minimum

def reading_isLeast_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@reading_isLeast) (Realization Minimum.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReading.reading_isLeast_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReading.Minimum.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Minimum.arena⟩
  objectArena := .source ⟨Minimum.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Minimum.arena ⟨Minimum.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Minimum.signature (fun _ _ ε => min 0 ε) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.TwoCellReading
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The zero partners for positive `ε`. -/
namespace ZeroPartners

abbrev signature : Signature where
  Params := ℝ
  State _ := unitary ℍ[ℝ] × unitary ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Set (unitary ℍ[ℝ] × unitary ℍ[ℝ])
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ x => ({(x.1, -x.2), (-x.1, x.2)} : Set (unitary ℍ[ℝ] × unitary ℍ[ℝ]))) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (∅ : Set (unitary ℍ[ℝ] × unitary ℍ[ℝ]))) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {ε : ℝ} (_hε : 0 < ε) (x : unitary ℍ[ℝ] × unitary ℍ[ℝ]),
    {y | reading ε x y = 0} = r.readout () ε x ∧ ((x.1, -x.2) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) ≠ (-x.1, x.2)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h1 := (h (ε := 1) one_pos ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ])).1
  have h2 := (reading_zero_set_of_pos one_pos ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ])).1
  have hm : ((1 : unitary ℍ[ℝ]), (-1 : unitary ℍ[ℝ])) ∈ {y | reading 1 ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) y = 0} := by
    rw [h2]
    exact Set.mem_insert _ _
  rw [h1] at hm
  change ((1 : unitary ℍ[ℝ]), (-1 : unitary ℍ[ℝ])) ∈ (∅ : Set (unitary ℍ[ℝ] × unitary ℍ[ℝ])) at hm
  exact hm

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]), ((-1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]), fun h => ?_⟩
  have hm : ((1 : unitary ℍ[ℝ]), (-1 : unitary ℍ[ℝ])) ∈ actual.readout () (1 : ℝ) ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) :=
    Set.mem_insert _ _
  rw [h] at hm
  change ((1 : unitary ℍ[ℝ]), (-1 : unitary ℍ[ℝ])) ∈
    ({((-1 : unitary ℍ[ℝ]), -(1 : unitary ℍ[ℝ])), (-(-1 : unitary ℍ[ℝ]), (1 : unitary ℍ[ℝ]))} : Set (unitary ℍ[ℝ] × unitary ℍ[ℝ])) at hm
  rcases Set.mem_insert_iff.1 hm with hm | hm
  · exact neg_one_ne_one (congrArg Prod.fst hm).symm
  · have h2 : (-1 : unitary ℍ[ℝ]) = 1 := congrArg Prod.snd (Set.mem_singleton_iff.1 hm)
    exact neg_one_ne_one h2

def source_registration : Registration arena (type_of% @reading_zero_set_of_pos) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reading_zero_set_of_pos, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end ZeroPartners

def reading_zero_set_of_pos_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@reading_zero_set_of_pos) (Realization ZeroPartners.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReading.reading_zero_set_of_pos_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReading.ZeroPartners.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨ZeroPartners.arena⟩
  objectArena := .source ⟨ZeroPartners.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ZeroPartners.arena ⟨ZeroPartners.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ZeroPartners.signature (fun _ _ x => ({(x.1, -x.2), (-x.1, x.2)} : Set (unitary ℍ[ℝ] × unitary ℍ[ℝ]))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.TwoCellReading
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The configuration with reading one for `ε < 1`. -/
namespace ReadingOne

abbrev signature : Signature where
  Params := ℝ
  State _ := unitary ℍ[ℝ] × unitary ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := unitary ℍ[ℝ] × unitary ℍ[ℝ]
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ x => x) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ])) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {ε : ℝ} (_hε : ε < 1) (x y : unitary ℍ[ℝ] × unitary ℍ[ℝ]),
    reading ε x y = 1 ↔ y = r.readout () ε x

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (0 : ℝ) < 1 := one_pos
  have h1 : ((-1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) = (1, 1) :=
    (h h0 ((-1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) (-1, 1)).1 ((reading_eq_one_iff_of_lt_one h0 _ _).2 rfl)
  exact neg_one_ne_one (congrArg Prod.fst h1)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨(0 : ℝ), ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]), ((-1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]),
    fun h => neg_one_ne_one (congrArg Prod.fst (show ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) = (-1, 1) from h)).symm⟩

def source_registration : Registration arena (type_of% @reading_eq_one_iff_of_lt_one) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reading_eq_one_iff_of_lt_one, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end ReadingOne

def reading_eq_one_iff_of_lt_one_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@reading_eq_one_iff_of_lt_one) (Realization ReadingOne.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReading.reading_eq_one_iff_of_lt_one_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReading.ReadingOne.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨ReadingOne.arena⟩
  objectArena := .source ⟨ReadingOne.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ReadingOne.arena ⟨ReadingOne.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ReadingOne.signature (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.TwoCellReading
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The configurations with reading one for `ε = 1`. -/
namespace JointFlip

abbrev signature : Signature where
  Params := Unit
  State _ := unitary ℍ[ℝ] × unitary ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := unitary ℍ[ℝ] × unitary ℍ[ℝ]
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ x => (-x.1, -x.2)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ])) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ x y : unitary ℍ[ℝ] × unitary ℍ[ℝ], reading 1 x y = 1 ↔ y = x ∨ y = r.readout () () x

theorem rejected : ¬ arena.Law constant := by
  intro h
  rcases (h ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) (-1, -1)).1 ((reading_one_eq_one_iff _ _).2 (Or.inr rfl)) with h1 | h1
  · exact neg_one_ne_one (congrArg Prod.fst (show ((-1, -1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) = (1, 1) from h1))
  · exact neg_one_ne_one (congrArg Prod.fst (show ((-1, -1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) = (1, 1) from h1))

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]), ((-1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]), fun h => ?_⟩
  have h1 : (-1 : unitary ℍ[ℝ]) = -(-1) :=
    congrArg Prod.fst (show ((-1, -1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) = (-(-1), -1) from h)
  rw [neg_neg] at h1
  exact neg_one_ne_one h1

def source_registration : Registration arena (type_of% @reading_one_eq_one_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reading_one_eq_one_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end JointFlip

def reading_one_eq_one_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@reading_one_eq_one_iff) (Realization JointFlip.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReading.reading_one_eq_one_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReading.JointFlip.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨JointFlip.arena⟩
  objectArena := .source ⟨JointFlip.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source JointFlip.arena ⟨JointFlip.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize JointFlip.signature (fun _ _ x => (-x.1, -x.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.TwoCellReading
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The second argument of the self reading. -/
namespace Self

abbrev signature : Signature where
  Params := ℝ
  State _ := unitary ℍ[ℝ] × unitary ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := unitary ℍ[ℝ] × unitary ℍ[ℝ]
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ x => x) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ])) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (ε : ℝ) (x : unitary ℍ[ℝ] × unitary ℍ[ℝ]), reading ε x (r.readout () ε x) = 1

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : reading 0 ((-1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) = 1 := h 0 ((-1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ])
  have h1 : reading 0 ((-1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) = 0 := (reading_symm 0 _ _).trans (reading_neg_fst 0 ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]))
  linarith

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨(0 : ℝ), ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]), ((-1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]),
    fun h => neg_one_ne_one (congrArg Prod.fst (show ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) = (-1, 1) from h)).symm⟩

def source_registration : Registration arena (type_of% @reading_self) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reading_self, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Self

def reading_self_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@reading_self) (Realization Self.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReading.reading_self_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReading.Self.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Self.arena⟩
  objectArena := .source ⟨Self.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Self.arena ⟨Self.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Self.signature (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.TwoCellReading
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The swapped argument of the symmetry identity. -/
namespace Symmetry

abbrev signature : Signature where
  Params := ℝ
  State _ := unitary ℍ[ℝ] × unitary ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := unitary ℍ[ℝ] × unitary ℍ[ℝ]
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ x => x) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ])) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (ε : ℝ) (x y : unitary ℍ[ℝ] × unitary ℍ[ℝ]), reading ε x y = reading ε y (r.readout () ε x)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : reading 0 ((-1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) = reading 0 ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) :=
    h 0 ((-1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ])
  have h1 : reading 0 ((-1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) = 0 := (reading_symm 0 _ _).trans (reading_neg_fst 0 ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]))
  rw [h1, reading_self] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨(0 : ℝ), ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]), ((-1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]),
    fun h => neg_one_ne_one (congrArg Prod.fst (show ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) = (-1, 1) from h)).symm⟩

def source_registration : Registration arena (type_of% @reading_symm) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reading_symm, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Symmetry

def reading_symm_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@reading_symm) (Realization Symmetry.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReading.reading_symm_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReading.Symmetry.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Symmetry.arena⟩
  objectArena := .source ⟨Symmetry.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Symmetry.arena ⟨Symmetry.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Symmetry.signature (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.TwoCellReading
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The value of the reading on the joint flip. -/
namespace JointFlipValue

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ ε => ε) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (ε : ℝ) (x : unitary ℍ[ℝ] × unitary ℍ[ℝ]), reading ε x (-x.1, -x.2) = r.readout () () ε

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (1 : ℝ) = 0 := (reading_neg_neg 1 ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ])).symm.trans (h 1 ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]))
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨(), (0 : ℝ), 1, fun h => by
    have h' : (0 : ℝ) = 1 := h
    norm_num at h'⟩

def source_registration : Registration arena (type_of% @reading_neg_neg) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reading_neg_neg, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end JointFlipValue

def reading_neg_neg_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@reading_neg_neg) (Realization JointFlipValue.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReading.reading_neg_neg_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReading.JointFlipValue.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨JointFlipValue.arena⟩
  objectArena := .source ⟨JointFlipValue.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source JointFlipValue.arena ⟨JointFlipValue.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize JointFlipValue.signature (fun _ _ ε => ε) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.TwoCellReading
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The configuration `(-x.1, x.2)` with reading zero. -/
namespace FirstFlip

abbrev signature : Signature where
  Params := ℝ
  State _ := unitary ℍ[ℝ] × unitary ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := unitary ℍ[ℝ] × unitary ℍ[ℝ]
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ x => (((-x.1, x.2)) : unitary ℍ[ℝ] × unitary ℍ[ℝ])) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ])) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (ε : ℝ) (x : unitary ℍ[ℝ] × unitary ℍ[ℝ]), reading ε x (r.readout () ε x) = 0

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : reading 0 ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) = 0 := h 0 ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ])
  rw [reading_self] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(0 : ℝ), ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]), ((-1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]), fun h => ?_⟩
  have h' : (-1 : unitary ℍ[ℝ]) = - -1 := congrArg Prod.fst h
  rw [neg_neg] at h'
  exact neg_one_ne_one h'

def source_registration : Registration arena (type_of% @reading_neg_fst) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reading_neg_fst, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end FirstFlip

def reading_neg_fst_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@reading_neg_fst) (Realization FirstFlip.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReading.reading_neg_fst_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReading.FirstFlip.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨FirstFlip.arena⟩
  objectArena := .source ⟨FirstFlip.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FirstFlip.arena ⟨FirstFlip.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FirstFlip.signature (fun _ _ x => (((-x.1, x.2)) : unitary ℍ[ℝ] × unitary ℍ[ℝ])) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.TwoCellReading
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The configuration `(x.1, -x.2)` with reading zero. -/
namespace SecondFlip

abbrev signature : Signature where
  Params := ℝ
  State _ := unitary ℍ[ℝ] × unitary ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := unitary ℍ[ℝ] × unitary ℍ[ℝ]
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ x => (((x.1, -x.2)) : unitary ℍ[ℝ] × unitary ℍ[ℝ])) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ])) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (ε : ℝ) (x : unitary ℍ[ℝ] × unitary ℍ[ℝ]), reading ε x (r.readout () ε x) = 0

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : reading 0 ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) = 0 := h 0 ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ])
  rw [reading_self] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(0 : ℝ), ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]), ((1, -1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]), fun h => ?_⟩
  have h' : (-1 : unitary ℍ[ℝ]) = - -1 := congrArg Prod.snd h
  rw [neg_neg] at h'
  exact neg_one_ne_one h'

def source_registration : Registration arena (type_of% @reading_neg_snd) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reading_neg_snd, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end SecondFlip

def reading_neg_snd_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@reading_neg_snd) (Realization SecondFlip.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReading.reading_neg_snd_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReading.SecondFlip.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨SecondFlip.arena⟩
  objectArena := .source ⟨SecondFlip.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source SecondFlip.arena ⟨SecondFlip.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize SecondFlip.signature (fun _ _ x => (((x.1, -x.2)) : unitary ℍ[ℝ] × unitary ℍ[ℝ])) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.TwoCellReading
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReading
