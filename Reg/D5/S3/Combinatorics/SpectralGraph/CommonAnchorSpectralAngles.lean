import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles

/-! Determinant and spectrum observations for common-anchor matrices. -/

namespace Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles
open Reg.Support.SingleDependentReadout (sensitivity)
open scoped BigOperators Matrix

noncomputable section

universe u

namespace Determinant

private abbrev Parameters := Σ R : Type u, Σ _ : CommRing R, ℕ

abbrev signature : Signature where
  Params := Parameters.{u}
  State p := Matrix (Fin (p.2.2 + 1)) (Fin (p.2.2 + 1)) p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p M =>
    letI : CommRing p.1 := p.2.1
    M.det) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => @Zero.zero p.1 (letI : CommRing p.1 := p.2.1; inferInstance))
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law readout := ∀ {R : Type u} [inst : CommRing R] {n : ℕ} (w v : Fin (n + 1) → R) (z : R),
    readout.readout () ⟨R, inst, n⟩ (Matrix.scalar (Fin (n + 1)) z - anchorMatrix w v) =
      z ^ (n + 1) - ∑ j : Fin (n + 1),
        (v j * ∏ k : Fin (n + 1), (if k < j then w k else 1)) * z ^ (n - j.val)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hfalse := @h (ULift.{u} ℤ) inferInstance 0 (fun _ => 0) (fun _ => 0) 1
  have h01 : (0 : ULift.{u} ℤ) ≠ 1 := zero_ne_one
  have hz : (Zero.zero : ULift.{u} ℤ) = 1 := by
    simpa [rejected, realize] using hfalse
  exact h01 hz

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨ULift.{u} ℤ, inferInstance, 0⟩, 0, 1, ?_⟩
  exact fun h => zero_ne_one ((Matrix.det_zero (n := Fin 1) (R := ULift.{u} ℤ)).symm.trans
    (h.trans Matrix.det_one))

def family : Registration arena.{u} (type_of% (@det_anchor.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@det_anchor.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@det_anchor.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles.det_anchor.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles.Determinant.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p M =>
    letI : CommRing p.1 := p.2.1
    M.det) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles
    definition := none
    coordinates := #[0, 2]
    readouts := #[{ path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
                    stateBinder := 0
                    functionOperand := false
                    stateOperand := some #["arg"]
                    booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Determinant

namespace ExactAngle

abbrev signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (fun _ => Set ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => spectrum ℂ A) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law readout := ∀ {n : ℕ} (T : Finset (Fin (n + 1))) (_hT : Fin.last n ∉ T)
      (θ r : ℝ) (_hr : r ≠ 0),
    let s : T → ℝ := fun j => Real.sin (((n - j.val.val : ℕ) : ℝ) * θ)
    let c : T → ℝ := fun j => Real.cos (((n - j.val.val : ℕ) : ℝ) * θ)
    let S := Real.sin (((n + 1 : ℕ) : ℝ) * θ)
    let C := Real.cos (((n + 1 : ℕ) : ℝ) * θ)
    (∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, ExactSupport T A ∧
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ readout.readout () n
        (A.map (fun x => (x : ℂ)))) ↔
        ((∀ j, s j = 0) ∧ S = 0) ∨
          ((∃ j, s j ≠ 0) ∧
            ¬(S = 0 ∧ ∃ p, s p ≠ 0 ∧ ∀ j, j ≠ p → s j = 0) ∧
            ¬(∃ k : ℝ, (∀ j, c j = k * s j) ∧ C = k * S))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨A, _, hmem⟩ := (h (n := 1) ∅ (by simp) 0 1 one_ne_zero).2
    (Or.inl ⟨by simp, by simp⟩)
  exact hmem

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  change spectrum ℂ (0 : Matrix (Fin 1) (Fin 1) ℂ) ≠ spectrum ℂ 1
  rw [spectrum.zero_eq, spectrum.one_eq]
  intro h
  exact zero_ne_one (Set.singleton_injective h)

def family : Registration arena (type_of% (@exact_spectral_angle)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exact_spectral_angle, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exact_spectral_angle) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles.exact_spectral_angle.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles.ExactAngle.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => spectrum ℂ A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles
    definition := none
    coordinates := #[0]
    readouts := #[{ path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "fn", "arg"]
                    stateBinder := 0
                    functionOperand := false
                    stateOperand := some #["arg"]
                    booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExactAngle

namespace SixVertex

abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Matrix (Fin 6) (Fin 6) ℂ) (fun _ => Set ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => spectrum ℂ A) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => Set.univ) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law readout :=
    let T : Finset (Fin 6) := {3, 4}
    (∃ A : Matrix (Fin 6) (Fin 6) ℝ,
      (∀ dst src, A dst src ≠ 0 → AllowedArc T src dst) ∧
      Complex.I ∈ spectrum ℂ (A.map (fun x => (x : ℂ)))) ∧
    (∀ A : Matrix (Fin 6) (Fin 6) ℝ, ExactSupport T A → ∀ r : ℝ, r ≠ 0 →
      (r : ℂ) * Complex.I ∉ readout.readout () () (A.map (fun x => (x : ℂ)))) ∧
    (Nat.gcd 1 2 ∣ 6 ∧ (∀ k : ℕ, 0 < k → k < 4 → k ∣ 6) ∧ ¬ (4 ∣ 6) ∧
      (6 - 1) / 4 < (2 : ℕ))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let A : Matrix (Fin 6) (Fin 6) ℝ := anchorMatrix (fun _ => 1) ![0, 0, 0, 1, 1, 1]
  have hA : ExactSupport {3, 4} A := by
    intro dst src
    fin_cases dst <;> fin_cases src <;> norm_num [A, anchorMatrix, AllowedArc, Fin.ext_iff]
  exact h.2.1 A hA 1 one_ne_zero (by trivial)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change spectrum ℂ (0 : Matrix (Fin 6) (Fin 6) ℂ) ≠ spectrum ℂ 1
  rw [spectrum.zero_eq, spectrum.one_eq]
  intro h
  exact zero_ne_one (Set.singleton_injective h)

def family : Registration arena (type_of% six_cycle_support_contrast) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨six_cycle_support_contrast, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@six_cycle_support_contrast) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles.six_cycle_support_contrast.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles.SixVertex.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => spectrum ℂ A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles
    definition := none
    coordinates := #[]
    readouts := #[{ path := #["body", "arg", "fn", "arg", "body", "body", "body", "body", "arg", "fn", "arg"]
                    stateBinder := 0
                    functionOperand := false
                    stateOperand := some #["arg"]
                    booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SixVertex

end

end Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles
