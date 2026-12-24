import D5.S3.Quantum.AURICOmega.Subdivision.EdgeHalf
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift

/-! Source-realized audit of the classification at the constant `1/2`. The registration reads
the constant `2⁻¹` of the statement as the inverse of the numeral `2`; the rejected reading takes
the constant `1` instead, and fails over the rationals at the slope `2`: for the constant `1` the
slope `2 = 1 + 1 / 1` is a vertex, while `2 * j = 2 ^ k - j`, that is `3 * j = 2 ^ k`, has no
solution. The field `Q` is that of the edge subdivision registration. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeHalf
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.EdgeHalf
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

open Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision (Q)

/-- Parameters: a field. The state is an element of the field, the observation its inverse. -/
private abbrev invFamily : Signature :=
  Reg.Support.UniverseSingleReadout.signature ((F : Type u) × Field F) (fun p => p.1)
    (fun p => p.1)

namespace Half
def actual : Realization invFamily.{u} :=
  realize invFamily (fun _ p x => letI := p.2; x⁻¹) (fun e => nomatch e)

private def rejected : Realization invFamily.{u} :=
  realize invFamily (fun _ p _ => letI := p.2; 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := invFamily.{u}
  Law r := ∀ {F : Type u} [field : Field F] (t : F),
    EdgeVertex (r.readout () ⟨F, field⟩ 2) t ↔
      (∃ k j : ℕ, 0 < j ∧ j < 2 ^ k ∧ t * j = 2 ^ k - j) ∧
        ((2 : F) ≠ 0 ∨ t = 0 ∨ t = 1)

/-- With the constant `1` the slope `2 = 1 + 1 / 1` is a vertex, while `2 * j = 2 ^ k - j`,
that is `3 * j = 2 ^ k`, has no solution in naturals. -/
private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have hv : EdgeVertex (1 : Q.{u}) 2 := by
    have e : (1 : Q.{u}) + 1 / 1 = 2 := by
      apply ULift.ext
      simp only [ULift.add_down, ULift.div_down, ULift.one_down, ULift.down_ofNat]; norm_num
    have := EdgeVertex.right (EdgeVertex.root (lam := (1 : Q.{u})))
    rwa [e] at this
  obtain ⟨⟨k, j, -, -, hkj⟩, -⟩ := (h (F := Q.{u}) 2).1 hv
  have hq : (2 : ℚ) * j = 2 ^ k - j := by
    have := congrArg ULift.down hkj
    simpa only [ULift.mul_down, ULift.sub_down, ULift.pow_down, ULift.down_natCast,
      ULift.down_ofNat] using this
  have h3 : 3 * j = 2 ^ k := by
    have : ((3 * j : ℕ) : ℚ) = ((2 ^ k : ℕ) : ℚ) := by push_cast; linear_combination hq
    exact_mod_cast this
  have hd : 3 ∣ 2 ^ k := ⟨j, h3.symm⟩
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd
  omega

private theorem dependence : ObservationalDependence invFamily.{u} actual.{u} := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance⟩, 1, 0, ?_⟩
  change (1 : Q.{u})⁻¹ ≠ (0 : Q.{u})⁻¹
  simp

def source : Registration arena.{u} (type_of% @edgeVertex_half_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@edgeVertex_half_iff.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edgeVertex_half_iff.{u}) (Realization invFamily.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgeHalf.edgeVertex_half_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeHalf.Half.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeHalf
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
end Half

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeHalf
