import D5.S3.Geometry.Rotations.RationalAxisProducts.MissedRotations
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registrations for the rotations missed by axis rotations over a single prime. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.MissedRotations

open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.MissedRotations
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Quaternion Matrix
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.RotationIsomorphism
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.Denominators
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.AxisRotations
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.SinglePrimeWords

namespace Dichotomy

private abbrev sig : Signature :=
  signature Unit (fun _ => ℕ) (fun _ => Subgroup SO3)

private def actual : Realization sig :=
  realize sig (fun _ _ p => primeAxisGroup p)
    (fun e => nomatch e)

/-- The full group of rational rotations misses nothing. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    ∀ {p : ℕ} (_ : p.Prime),
      (p = 2 ∨ p = 5 →
        (primeAxisGroup p : Set SO3) = {R : SO3 | ∀ l : ℕ, l.Prime → l ∣ lcd R → l = p}) ∧
        (p ≠ 2 → p ≠ 5 →
          ∃ R : SO3, lcd (R : Matrix (Fin 3) (Fin 3) ℚ) = p ∧ R ∉ r.readout () () p)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨R, -, hR⟩ := (h (p := 3) (by norm_num)).2 (by norm_num) (by norm_num)
  exact hR (Subgroup.mem_top R)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 5, 13, fun e => ?_⟩
  have e' : primeAxisGroup 5 = primeAxisGroup 13 := e
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h9⟩ := denominator_thirteen_detour
  have m5 : ∀ R : SO3, (∃ b, R ∈ axisRot b) → lcd (R : Matrix (Fin 3) (Fin 3) ℚ) = 5 →
      R ∈ primeAxisGroup 13 := fun R hR hl => by
    rw [← e']
    refine Subgroup.subset_closure (Or.inl ⟨hR, fun l hl' hd => ?_⟩)
    rw [hl] at hd
    exact (Nat.prime_dvd_prime_iff_eq hl' (by norm_num)).mp hd
  have m13 : rot (cls (axisZ 1 3 2)) ∈ primeAxisGroup 13 := by
    refine Subgroup.subset_closure (Or.inl ⟨⟨1, h3⟩, fun l hl' hd => ?_⟩)
    rw [h6] at hd
    exact (Nat.prime_dvd_prime_iff_eq hl' (by norm_num)).mp hd
  refine h9 ?_
  rw [h1]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (m5 _ ⟨0, h2⟩ h5) m13) (m5 _ ⟨2, h4⟩ h7)

def source : Registration arena (type_of% @primeAxisGroup_dichotomy) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@primeAxisGroup_dichotomy, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@primeAxisGroup_dichotomy) (Realization sig) Unit Unit where
  unitName := .str ``primeAxisGroup_dichotomy "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ p => primeAxisGroup p)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.RationalAxisProducts.MissedRotations
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Dichotomy

namespace Diagonal

private abbrev sig : Signature :=
  signature Unit (fun _ => SO3) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ R => lcd (R : Matrix (Fin 3) (Fin 3) ℚ))
    (fun e => nomatch e)

/-- A constant denominator three would exclude the identity from the group for the prime three. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 3) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    ∀ {p : ℕ} (_ : p.Prime) {R : SO3} (_ : (R : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ 1 = 1)
        (_ : r.readout () () R = p),
      R ∉ primeAxisGroup p

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h (p := 3) (by norm_num) (R := 1) (Matrix.one_mulVec 1) rfl (Subgroup.one_mem _)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), rot (cls (axisZ 0 1 (-2))), rot (cls (axisZ 1 3 2)), fun e => ?_⟩
  have e' : lcd (rot (cls (axisZ 0 1 (-2))) : Matrix (Fin 3) (Fin 3) ℚ) =
    lcd (rot (cls (axisZ 1 3 2)) : Matrix (Fin 3) (Fin 3) ℚ) := e
  rw [denominator_thirteen_detour.2.2.2.2.1, denominator_thirteen_detour.2.2.2.2.2.1] at e'
  norm_num at e'

def source : Registration arena (type_of% @diagonal_not_mem_primeAxisGroup) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@diagonal_not_mem_primeAxisGroup, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@diagonal_not_mem_primeAxisGroup) (Realization sig) Unit Unit where
  unitName := .str ``diagonal_not_mem_primeAxisGroup "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ R => lcd (R : Matrix (Fin 3) (Fin 3) ℚ))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.RationalAxisProducts.MissedRotations
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Diagonal

namespace Detour

private abbrev sig : Signature :=
  signature Unit (fun _ => Matrix (Fin 3) (Fin 3) ℚ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ M => lcd M)
    (fun e => nomatch e)

/-- A constant denominator one contradicts the value thirteen. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    rot (cls ⟨1, 2, 2, 2⟩) = rot (cls (axisZ 0 1 (-2))) * rot (cls (axisZ 1 3 2)) *
      rot (cls (axisZ 2 1 (-2))) ∧
    rot (cls (axisZ 0 1 (-2))) ∈ axisRot 0 ∧ rot (cls (axisZ 1 3 2)) ∈ axisRot 1 ∧
    rot (cls (axisZ 2 1 (-2))) ∈ axisRot 2 ∧
    lcd (rot (cls (axisZ 0 1 (-2))) : Matrix (Fin 3) (Fin 3) ℚ) = 5 ∧
    lcd (rot (cls (axisZ 1 3 2)) : Matrix (Fin 3) (Fin 3) ℚ) = 13 ∧
    lcd (rot (cls (axisZ 2 1 (-2))) : Matrix (Fin 3) (Fin 3) ℚ) = 5 ∧
    r.readout () () (rot (cls ⟨1, 2, 2, 2⟩) : Matrix (Fin 3) (Fin 3) ℚ) = 13 ∧
    rot (cls ⟨1, 2, 2, 2⟩) ∉ primeAxisGroup 13

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 : (1 : ℕ) = 13 := h.2.2.2.2.2.2.2.1
  norm_num at h1

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), (rot (cls (axisZ 0 1 (-2))) : Matrix (Fin 3) (Fin 3) ℚ),
    (rot (cls (axisZ 1 3 2)) : Matrix (Fin 3) (Fin 3) ℚ), fun e => ?_⟩
  have e' : lcd (rot (cls (axisZ 0 1 (-2))) : Matrix (Fin 3) (Fin 3) ℚ) =
    lcd (rot (cls (axisZ 1 3 2)) : Matrix (Fin 3) (Fin 3) ℚ) := e
  rw [denominator_thirteen_detour.2.2.2.2.1, denominator_thirteen_detour.2.2.2.2.2.1] at e'
  norm_num at e'

def source : Registration arena (type_of% @denominator_thirteen_detour) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@denominator_thirteen_detour, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@denominator_thirteen_detour) (Realization sig) Unit Unit where
  unitName := .str ``denominator_thirteen_detour "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ M => lcd M)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.RationalAxisProducts.MissedRotations
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "arg", "arg", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Detour

end Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.MissedRotations
