import D5.S3.Geometry.AngularReadouts.FixedQueryCosinePairs
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Exact source readout for the integer query cube radius. -/

namespace Reg.D5.S3.Geometry.AngularReadouts.FixedQueryCosinePairs

open _root_.D5.S3.Geometry.AngularReadouts.FixedQueryCosinePairs
open _root_.D5.S3.Geometry.AngularReadouts.ProjectiveCosineGates (gate)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open scoped LinearAlgebra.Projectivization

set_option autoImplicit false

noncomputable section

private abbrev V := EuclideanSpace ℝ (Fin 4)

private abbrev sig := signature Unit (fun _ => ℤ) (fun _ => ℤ)

private def actual : Realization sig := realize sig (fun _ _ t => t) (fun e => nomatch e)

private def erased : Realization sig := realize sig (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ r : ℤ, 31 ≤ r →
      ∃ S : Finset {x : V // x ≠ 0},
        (∀ q, q ∈ S ↔ InCube (R.readout () () r) q) ∧
        ∀ a b c d : ℙ ℝ V,
          (∀ q ∈ S, gate (1/8) a q + gate (1/8) b q =
            gate (1/8) c q + gate (1/8) d q) →
          (a = c ∧ b = d) ∨ (a = d ∧ b = c)

private def e (i : Fin 4) : V := EuclideanSpace.single i 1

private theorem ene (i : Fin 4) : e i ≠ 0 := by
  intro h
  have h' := congrArg (fun x : V => x i) h
  simp [e] at h'

private def ray (i : Fin 4) : ℙ ℝ V := Projectivization.mk ℝ (e i) (ene i)

private theorem distinct : ray 0 ≠ ray 1 := by
  intro h
  obtain ⟨r, he⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 h
  have hh := congrArg (fun x : V => x 0) he
  have neq : (0 : Fin 4) ≠ 1 := by decide
  simp [e, neq] at hh

private theorem bad : ¬ arena.Law erased := by
  intro h
  obtain ⟨S, hm, recovers⟩ := h 31 (by norm_num)
  have empty (q : {x : V // x ≠ 0}) (hq : q ∈ S) : False := by
    have hh := (hm q).1 hq
    change InCube (-1) q at hh
    obtain ⟨p, _, hp⟩ := hh
    linarith only [hp 0, abs_nonneg (p.val 0)]
  rcases recovers (ray 0) (ray 0) (ray 1) (ray 1)
      (fun q hq => (empty q hq).elim) with h | h
  · exact distinct h.1
  · exact distinct h.1

def source : Registration arena (type_of% @cube_recovers) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cube_recovers, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := fun _ => ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cube_recovers) (Realization sig) Unit Unit where
  unitName := .str ``cube_recovers "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ t => t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.FixedQueryCosinePairs
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "fn", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end

end Reg.D5.S3.Geometry.AngularReadouts.FixedQueryCosinePairs
