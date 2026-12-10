import D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Data.Rat.Lemmas

/-! Source-realized audits of the edge subdivision vertices. Each registration reads a datum or
a decidable comparison that occurs in the statement itself: the sign of the slope, the lower
bound of the slope, the reduced denominator of the constant, or the reduced denominator of the
slope. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

private abbrev Q := ULift.{u} ℚ
private instance : IsStrictOrderedRing Q.{u} :=
  Function.Injective.isStrictOrderedRing (R := ℚ) ULift.down rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl

private theorem half_eq_left_one : (1 / 2 : ℚ) = 1 * 1 / (1 + 1 * 1) := by norm_num

/-! ### Ordered fields: the field and its order are parameters, the slope is the state. -/

/-- Parameters: a field with a linear order. The observation is `0 < t`. -/
private abbrev signFamily : Signature :=
  Reg.Support.UniverseSingleReadout.signature ((F : Type u) × (_ : Field F) × LinearOrder F)
    (fun p => p.1) (fun _ => Bool)

namespace Positive
def actual : Realization signFamily.{u} :=
  realize signFamily (fun _ p t => letI := p.2.1; letI := p.2.2; decide (0 < t))
    (fun e => nomatch e)

private def rejected : Realization signFamily.{u} :=
  realize signFamily (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signFamily.{u}
  Law r := ∀ {F : Type u} [field : Field F] [order : LinearOrder F] [IsStrictOrderedRing F]
    {lam t : F}, 0 < lam → EdgeVertex lam t → r.readout () ⟨F, field, order⟩ t = true

private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  exact Bool.false_ne_true (h (F := Q.{u}) (lam := 1) (t := 1) one_pos EdgeVertex.root)

private theorem dependence : ObservationalDependence signFamily.{u} actual.{u} := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance, inferInstance⟩, 1, 0, ?_⟩
  change decide ((0 : Q.{u}) < 1) ≠ decide ((0 : Q.{u}) < 0)
  simp

def source : Registration arena.{u} (type_of% @pos_of_edgeVertex.{u}) where
  actual := actual
  bridge := by simp only [actual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [arena, actual, realize, decide_eq_true_eq] using
    @pos_of_edgeVertex.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pos_of_edgeVertex.{u}) (Realization signFamily.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision.pos_of_edgeVertex.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision.Positive.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signFamily.{u}
    (fun _ p t => letI := p.2.1; letI := p.2.2; decide (0 < t)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Positive

/-- Parameters: a field with a linear order and the constant `lam`. The observation is
`(lam - 1) / lam < t`. -/
private abbrev boundFamily : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    ((F : Type u) × (_ : Field F) × (_ : LinearOrder F) × F) (fun p => p.1) (fun _ => Bool)

namespace LowerBound
def actual : Realization boundFamily.{u} :=
  realize boundFamily
    (fun _ p t => letI := p.2.1; letI := p.2.2.1; decide ((p.2.2.2 - 1) / p.2.2.2 < t))
    (fun e => nomatch e)

private def rejected : Realization boundFamily.{u} :=
  realize boundFamily (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := boundFamily.{u}
  Law r := ∀ {F : Type u} [field : Field F] [order : LinearOrder F] [IsStrictOrderedRing F]
    {lam t : F}, 0 < lam → EdgeVertex lam t → r.readout () ⟨F, field, order, lam⟩ t = true

private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  exact Bool.false_ne_true (h (F := Q.{u}) (lam := 1) (t := 1) one_pos EdgeVertex.root)

private theorem dependence : ObservationalDependence boundFamily.{u} actual.{u} := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance, inferInstance, 1⟩, 1, 0, ?_⟩
  change decide (((1 : Q.{u}) - 1) / 1 < 1) ≠ decide (((1 : Q.{u}) - 1) / 1 < 0)
  simp

def source : Registration arena.{u} (type_of% @lt_of_edgeVertex.{u}) where
  actual := actual
  bridge := by simp only [actual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [arena, actual, realize, decide_eq_true_eq] using
    @lt_of_edgeVertex.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@lt_of_edgeVertex.{u}) (Realization boundFamily.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision.lt_of_edgeVertex.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision.LowerBound.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize boundFamily.{u}
    (fun _ p t => letI := p.2.1; letI := p.2.2.1; decide ((p.2.2.2 - 1) / p.2.2.2 < t))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end LowerBound

/-! ### A rational statement without parameters. -/

private abbrev ratNat : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℚ) (fun _ => ℕ)

/-! `edgeVertex_num_den`: the observation is the reduced denominator `lam.den` inside the
coprimality clause, the state is the constant `lam`. -/
namespace NumDen
def actual : Realization ratNat :=
  realize ratNat (fun _ _ lam => lam.den) (fun e => nomatch e)

private def rejected : Realization ratNat :=
  realize ratNat (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := ratNat
  Law r := ∀ {lam t : ℚ}, EdgeVertex lam t →
    Nat.Coprime t.den (r.readout () () lam) ∧ (lam.den : ℤ) ∣ t.num - t.den

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hv : EdgeVertex (1 : ℚ) (1 / 2) := by
    rw [half_eq_left_one]; exact EdgeVertex.root.left
  have := (h hv).1
  simp only [rejected, realize, Nat.coprime_zero_right] at this
  rw [one_div, Rat.inv_ofNat_den] at this
  exact absurd this (by norm_num)

private theorem dependence : ObservationalDependence ratNat actual := by
  intro _; refine ⟨(), 1, 1 / 2, ?_⟩
  change (1 : ℚ).den ≠ (1 / 2 : ℚ).den
  rw [one_div, Rat.inv_ofNat_den]; decide

def source : Registration arena (type_of% @edgeVertex_num_den) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@edgeVertex_num_den, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edgeVertex_num_den) (Realization ratNat) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision.edgeVertex_num_den.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision.NumDen.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ratNat (fun _ _ lam => lam.den) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end NumDen

/-! `edgeVertex_num_add_den`: the observation is the reduced denominator `t.den` inside the sum
`t.num + t.den`, the state is the slope `t`. -/
namespace NumAddDen
def actual : Realization ratNat :=
  realize ratNat (fun _ _ t => t.den) (fun e => nomatch e)

private def rejected : Realization ratNat :=
  realize ratNat (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := ratNat
  Law r := ∀ {lam t : ℚ}, EdgeVertex lam t → ∀ {d : ℤ}, Odd d → d ∣ 2 * lam.num - lam.den →
    IsCoprime (t.num + ((r.readout () () t : ℕ) : ℤ)) d

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h3 : (3 : ℤ) ∣ 2 * (2 : ℚ).num - (2 : ℚ).den := by
    rw [Rat.num_ofNat, Rat.den_ofNat]; norm_num
  have := h (lam := 2) (t := 1) EdgeVertex.root (d := 3) ⟨1, by norm_num⟩ h3
  simp only [rejected, realize, Rat.num_one] at this
  have h4 : (1 : ℤ) + ((2 : ℕ) : ℤ) = 3 := by norm_num
  rw [h4, isCoprime_self, Int.isUnit_iff] at this
  omega

private theorem dependence : ObservationalDependence ratNat actual := by
  intro _; refine ⟨(), 1, 1 / 2, ?_⟩
  change (1 : ℚ).den ≠ (1 / 2 : ℚ).den
  rw [one_div, Rat.inv_ofNat_den]; decide

def source : Registration arena (type_of% @edgeVertex_num_add_den) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@edgeVertex_num_add_den, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edgeVertex_num_add_den) (Realization ratNat) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision.edgeVertex_num_add_den.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision.NumAddDen.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ratNat (fun _ _ t => t.den) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end NumAddDen

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
