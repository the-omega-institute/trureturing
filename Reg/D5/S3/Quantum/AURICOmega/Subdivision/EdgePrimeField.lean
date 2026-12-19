import D5.S3.Quantum.AURICOmega.Subdivision.EdgePrimeField
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
import Reg.Support.UniverseSingleReadout

/-! Source-realized audits of the two classifications over prime fields. The registration of
`edgeVertex_one_iff_exists_rat` reads the constant `1` of `EdgeVertex 1 t` as the value of its
numeral instance; the rejected reading takes the constant `2` instead, and fails over the
rationals at the slope `2`: `2` is a positive rational, while every vertex `t` with the constant
`2` has `t.num + t.den` coprime to `3`, which divides `2 * 2 - 1`, and `2 + 1 = 3`. The
registration of `edgeVertex_half_iff_of_charP` reads the constant `2⁻¹` as the inverse of the
numeral `2`; the rejected reading takes the constant `1` instead, and fails in the field with
three elements, of characteristic `3` with `2 ≠ 0`, at the slope `2`: for the constant `1` the
slope `2 = 1 + 1 / 1` is a vertex, while `2 = -1` there. The rationals and the field with three
elements are lifted to every universe. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgePrimeField
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.EdgePrimeField
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

open Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision (Q)

/-! ### `edgeVertex_one_iff_exists_rat`: the constant `1` of `EdgeVertex 1 t` -/

namespace Rational

/-- A vertex over the lifted rationals is a vertex over the rationals. -/
private theorem edgeVertex_down {lam t : Q.{u}} (h : EdgeVertex lam t) :
    EdgeVertex lam.down t.down := by
  induction h with
  | root => exact EdgeVertex.root
  | left _ ih =>
    simp only [ULift.div_down, ULift.mul_down, ULift.add_down, ULift.one_down]
    exact EdgeVertex.left ih
  | right _ ih =>
    simp only [ULift.div_down, ULift.add_down, ULift.one_down]
    exact EdgeVertex.right ih

/-- Parameters: a field. The state is a numeral instance for `1`, the observation its value. -/
private abbrev oneFamily : Signature :=
  Reg.Support.UniverseSingleReadout.signature ((F : Type u) × Field F)
    (fun p => OfNat p.1 (nat_lit 1)) (fun p => p.1)

def actual : Realization oneFamily.{u} :=
  realize oneFamily (fun _ p o => @OfNat.ofNat p.1 (nat_lit 1) o) (fun e => nomatch e)

private def rejected : Realization oneFamily.{u} :=
  realize oneFamily (fun _ p _ => letI := p.2; 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := oneFamily.{u}
  Law r := ∀ {F : Type u} [field : Field F] (t : F),
    EdgeVertex (r.readout () ⟨F, field⟩ One.toOfNat1) t ↔ ∃ q : ℚ, 0 < q ∧ (q : F) = t

/-- With the constant `2` the slope `2`, a positive rational, would be a vertex; but every vertex
`t` with the constant `2` has `t.num + t.den` coprime to `3`, which divides `2 * 2 - 1`, while
`2 + 1 = 3`. -/
private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have hv : EdgeVertex (2 : Q.{u}) 2 :=
    (h (F := Q.{u}) 2).2 ⟨2, two_pos, ULift.ext (by
      simp only [ULift.down_ratCast, ULift.down_ofNat]; norm_num)⟩
  have hq : EdgeVertex (2 : ℚ) 2 := by
    simpa only [ULift.down_ofNat] using edgeVertex_down hv
  have hc := edgeVertex_num_add_den hq (d := 3) (by decide) (by norm_num)
  norm_num [Int.isCoprime_iff_gcd_eq_one] at hc

/-- Over the lifted rationals the numeral instances with values `1` and `0` give `1` and `0`. -/
private theorem dependence : ObservationalDependence oneFamily.{u} actual.{u} := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance⟩, ⟨1⟩, ⟨0⟩, ?_⟩
  change (1 : Q.{u}) ≠ 0
  exact one_ne_zero

def source : Registration arena.{u} (type_of% @edgeVertex_one_iff_exists_rat.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@edgeVertex_one_iff_exists_rat.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edgeVertex_one_iff_exists_rat.{u}) (Realization oneFamily.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgePrimeField.edgeVertex_one_iff_exists_rat.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgePrimeField.Rational.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize oneFamily.{u} (fun _ p o => @OfNat.ofNat p.1 (nat_lit 1) o)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgePrimeField
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Rational

/-! ### `edgeVertex_half_iff_of_charP`: the constant `2⁻¹` of `EdgeVertex 2⁻¹ t` -/

namespace PrimeHalf

/-- The field with three elements, lifted. -/
private abbrev Z3 := ULift.{u} (ZMod 3)

/-- Parameters: a field. The state is an element of the field, the observation its inverse. -/
private abbrev invFamily : Signature :=
  Reg.Support.UniverseSingleReadout.signature ((F : Type u) × Field F) (fun p => p.1)
    (fun p => p.1)

def actual : Realization invFamily.{u} :=
  realize invFamily (fun _ p x => letI := p.2; x⁻¹) (fun e => nomatch e)

private def rejected : Realization invFamily.{u} :=
  realize invFamily (fun _ p _ => letI := p.2; 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := invFamily.{u}
  Law r := ∀ {F : Type u} [field : Field F] {p : ℕ} [CharP F p], p ≠ 0 → (2 : F) ≠ 0 →
    ∀ t : F, EdgeVertex (r.readout () ⟨F, field⟩ 2) t ↔ (∃ n : ℕ, (n : F) = t) ∧ t ≠ -1

/-- With the constant `1`, in the field with three elements, the slope `2 = 1 + 1 / 1` is a
vertex, while `2 = -1` there. -/
private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have h2 : (2 : Z3.{u}) ≠ 0 := fun h0 => absurd (congrArg ULift.down h0) (by
    simp only [ULift.down_ofNat, ULift.zero_down]; decide)
  have hv : EdgeVertex (1 : Z3.{u}) 2 := by
    have e : (1 : Z3.{u}) + 1 / 1 = 2 := by rw [div_one, one_add_one_eq_two]
    have := EdgeVertex.right (EdgeVertex.root (lam := (1 : Z3.{u})))
    rwa [e] at this
  have hm : (2 : Z3.{u}) = -1 := ULift.ext (by
    simp only [ULift.down_ofNat, ULift.neg_down, ULift.one_down]; decide)
  exact ((h (F := Z3.{u}) (p := 3) (by norm_num) h2 2).1 hv).2 hm

/-- Over the lifted rationals the states `1` and `0` give `1` and `0`. -/
private theorem dependence : ObservationalDependence invFamily.{u} actual.{u} := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance⟩, 1, 0, ?_⟩
  change (1 : Q.{u})⁻¹ ≠ (0 : Q.{u})⁻¹
  simp

def source : Registration arena.{u} (type_of% @edgeVertex_half_iff_of_charP.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@edgeVertex_half_iff_of_charP.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edgeVertex_half_iff_of_charP.{u}) (Realization invFamily.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgePrimeField.edgeVertex_half_iff_of_charP.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgePrimeField.PrimeHalf.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize invFamily.{u} (fun _ p x => letI := p.2; x⁻¹) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgePrimeField
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PrimeHalf

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgePrimeField
