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

namespace AnchorSpectrum

private abbrev Params := ℕ
abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Params
    (fun n => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (fun _ => Set ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => spectrum ℂ A) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law readout := ∀ {n : ℕ} (w v : Fin (n + 1) → ℝ) (z : ℂ),
    z ∈ readout.readout () n ((anchorMatrix w v).map (fun x => (x : ℂ))) ↔
      z ^ (n + 1) - ∑ j, ((cycleWeight w v j : ℝ) : ℂ) * z ^ (n - j.val) = 0

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hmem := (h (n := 0) (fun _ => 1) (fun _ => 1) 1).2
    (by simp [cycleWeight])
  exact hmem

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  change spectrum ℂ (0 : Matrix (Fin 1) (Fin 1) ℂ) ≠ spectrum ℂ 1
  rw [spectrum.zero_eq, spectrum.one_eq]
  intro h
  exact zero_ne_one (Set.singleton_injective h)

def family : Registration arena (type_of% (@anchor_spectrum)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@anchor_spectrum, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@anchor_spectrum) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles.anchor_spectrum.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles.AnchorSpectrum.family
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
    readouts := #[{ path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
                    stateBinder := 1
                    functionOperand := false
                    stateOperand := some #["arg"]
                    booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AnchorSpectrum

namespace ScaledSpectrum

private abbrev Params := ℕ
abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Params
    (fun n => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (fun _ => Set ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => spectrum ℂ A) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law readout := ∀ {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (r : ℝ) (_hr : r ≠ 0) (z : ℂ),
    (r : ℂ) * z ∈ readout.readout () n ((r • A).map (fun t => (t : ℂ))) ↔
      z ∈ spectrum ℂ (A.map (fun t => (t : ℂ)))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hm : (0 : ℂ) ∈ spectrum ℂ ((0 : Matrix (Fin 1) (Fin 1) ℝ).map
      (fun t => (t : ℂ))) := by simp [spectrum.zero_eq]
  exact (h (n := 0) 0 1 one_ne_zero 0).2 hm

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  change spectrum ℂ (0 : Matrix (Fin 1) (Fin 1) ℂ) ≠ spectrum ℂ 1
  rw [spectrum.zero_eq, spectrum.one_eq]
  intro h
  exact zero_ne_one (Set.singleton_injective h)

def family : Registration arena (type_of% (@scaled_spectrum)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scaled_spectrum, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@scaled_spectrum) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles.scaled_spectrum.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles.ScaledSpectrum.family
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
    readouts := #[{ path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
                    stateBinder := 3
                    functionOperand := false
                    stateOperand := some #["arg"]
                    booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ScaledSpectrum

namespace SupportData

private abbrev Params := Σ n : ℕ, Finset (Fin (n + 1))
abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Params
    (fun p => Matrix (Fin (p.1 + 1)) (Fin (p.1 + 1)) ℝ) (fun _ => Prop)

private def actual : Realization signature :=
  realize signature (fun _ p A => ExactSupport p.2 A) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law readout := ∀ {n : ℕ} (T : Finset (Fin (n + 1))) (w v : Fin (n + 1) → ℝ)
    (_hw : ∀ j, w j ≠ 0) (_hv : ∀ j, v j ≠ 0 ↔ j ∈ insert (Fin.last n) T),
    readout.readout () ⟨n, T⟩ (anchorMatrix w v)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h (n := 0) ∅ (fun _ => 1) (fun _ => 1) (fun _ => one_ne_zero)
    (by simp [Fin.forall_fin_succ])

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨0, ∅⟩, 0, 1, ?_⟩
  have hp : ExactSupport (∅ : Finset (Fin 1)) 1 := by
    simp [ExactSupport, AllowedArc, Fin.forall_fin_succ, Matrix.one_apply]
  have hn : ¬ ExactSupport (∅ : Finset (Fin 1)) 0 := by
    simp [ExactSupport, AllowedArc, Fin.forall_fin_succ]
  intro he
  change ExactSupport (∅ : Finset (Fin 1)) 0 = ExactSupport ∅ 1 at he
  exact hn (he.symm ▸ hp)

def family : Registration arena (type_of% (@support_data)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@support_data, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@support_data) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles.support_data.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles.SupportData.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p A => ExactSupport p.2 A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles
    definition := none
    coordinates := #[0, 1]
    readouts := #[{ path := #["body", "body", "body", "body", "body", "body"]
                    stateBinder := 2
                    functionOperand := false
                    stateOperand := some #["arg"]
                    booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SupportData

namespace RepresentExact

private abbrev Params := Σ n : ℕ, Finset (Fin (n + 1))
abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Params
    (fun p => Matrix (Fin (p.1 + 1)) (Fin (p.1 + 1)) ℝ) (fun _ => Prop)

private def actual : Realization signature :=
  realize signature (fun _ p A => ExactSupport p.2 A) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law readout := ∀ {n : ℕ} {T : Finset (Fin (n + 1))}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (_h : readout.readout () ⟨n, T⟩ A),
    ∃ w v : Fin (n + 1) → ℝ, (∀ j, w j ≠ 0) ∧
        (∀ j, v j ≠ 0 ↔ j ∈ insert (Fin.last n) T) ∧ A = anchorMatrix w v

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨w, v, _, hv, he⟩ := h (n := 0) (T := ∅) (A := 0) trivial
  have hn := (hv 0).2 (by simp)
  have hz := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) he
  exact hn (by simpa [anchorMatrix] using hz.symm)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨0, ∅⟩, 0, 1, ?_⟩
  have hp : ExactSupport (∅ : Finset (Fin 1)) 1 := by
    simp [ExactSupport, AllowedArc, Fin.forall_fin_succ, Matrix.one_apply]
  have hn : ¬ ExactSupport (∅ : Finset (Fin 1)) 0 := by
    simp [ExactSupport, AllowedArc, Fin.forall_fin_succ]
  intro he
  change ExactSupport (∅ : Finset (Fin 1)) 0 = ExactSupport ∅ 1 at he
  exact hn (he.symm ▸ hp)

def family : Registration arena (type_of% (@represent_exact)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@represent_exact, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@represent_exact) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles.represent_exact.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles.RepresentExact.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p A => ExactSupport p.2 A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles
    definition := none
    coordinates := #[0, 1]
    readouts := #[{ path := #["body", "body", "body", "type"]
                    stateBinder := 0
                    functionOperand := false
                    stateOperand := some #["arg"]
                    booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RepresentExact

namespace SupportScaling

private abbrev Params := Σ n : ℕ, Finset (Fin (n + 1))
abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Params
    (fun p => Matrix (Fin (p.1 + 1)) (Fin (p.1 + 1)) ℝ) (fun _ => Prop)

private def actual : Realization signature :=
  realize signature (fun _ p A => ExactSupport p.2 A) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law readout := ∀ {n : ℕ} (T : Finset (Fin (n + 1)))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : ℝ) (_hr : r ≠ 0),
    readout.readout () ⟨n,T⟩ (r • A) ↔ ExactSupport T A

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hp : ExactSupport (∅ : Finset (Fin 1)) 1 := by
    simp [ExactSupport, AllowedArc, Fin.forall_fin_succ, Matrix.one_apply]
  exact (h (n := 0) ∅ 1 1 one_ne_zero).2 hp

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨0, ∅⟩, 0, 1, ?_⟩
  have hp : ExactSupport (∅ : Finset (Fin 1)) 1 := by
    simp [ExactSupport, AllowedArc, Fin.forall_fin_succ, Matrix.one_apply]
  have hn : ¬ ExactSupport (∅ : Finset (Fin 1)) 0 := by
    simp [ExactSupport, AllowedArc, Fin.forall_fin_succ]
  intro he
  change ExactSupport (∅ : Finset (Fin 1)) 0 = ExactSupport ∅ 1 at he
  exact hn (he.symm ▸ hp)

def family : Registration arena (type_of% (@support_smul_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@support_smul_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@support_smul_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles.support_smul_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles.SupportScaling.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p A => ExactSupport p.2 A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles
    definition := none
    coordinates := #[0, 1]
    readouts := #[{ path := #["body", "body", "body", "body", "body", "fn", "arg"]
                    stateBinder := 2
                    functionOperand := false
                    stateOperand := some #["arg"]
                    booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SupportScaling

namespace BranchSum

private abbrev Params := ℕ
abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Params
    (fun n => Fin (n + 1) → ℂ) (fun _ => ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ f => ∑ j, f j) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law readout := ∀ {n : ℕ} (T : Finset (Fin (n + 1))) (_hT : Fin.last n ∉ T)
    (f : Fin (n + 1) → ℂ) (_hz : ∀ j, j ∉ insert (Fin.last n) T → f j = 0),
    readout.readout () n f = f (Fin.last n) + ∑ j : T, f j

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h (n := 0) ∅ (by simp) (fun _ => 1) (by simp [Fin.forall_fin_succ])
  have h01 : (0 : ℂ) = 1 := by simpa [rejected, realize] using hh
  exact zero_ne_one h01

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, fun _ => 0, fun _ => 1, ?_⟩
  simp [actual, realize]

def family : Registration arena (type_of% (@sum_branches)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sum_branches, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sum_branches) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles.sum_branches.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles.BranchSum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ f => ∑ j, f j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles
    definition := none
    coordinates := #[0]
    readouts := #[{ path := #["body", "body", "body", "body", "body", "fn", "arg"]
                    stateBinder := 1
                    functionOperand := false
                    stateOperand := some #["arg"]
                    booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BranchSum

namespace RayEquations

private abbrev Params := Σ ι : Type u, Σ _ : Fintype ι, (ι → ℝ)

abbrev signature : Signature where
  Params := Params.{u}
  State p := p.1 → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p x =>
    letI : Fintype p.1 := p.2.1
    dot p.2.2 x) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law readout := ∀ {ι : Type u} [inst : Fintype ι] (N : ℕ) (q : ι → ℕ)
    (θ : ℝ) (a : ι → ℝ) (b : ℝ),
    unitRay θ ^ N + (∑ j, (a j : ℂ) * unitRay θ ^ (q j)) + (b : ℂ) = 0 ↔
      readout.readout () ⟨ι, inst, fun j => Real.sin ((q j : ℝ) * θ)⟩ a =
        -Real.sin ((N : ℝ) * θ) ∧
      b = -(Real.cos ((N : ℝ) * θ) + dot (fun j => Real.cos ((q j : ℝ) * θ)) a)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hpoly : unitRay (Real.pi / 2) ^ 1 +
      (∑ j : ULift.{u} Unit, ((-1 : ℝ) : ℂ) * unitRay (Real.pi / 2) ^ 1) +
      ((0 : ℝ) : ℂ) = 0 := by simp
  have hh := (h (ι := ULift.{u} Unit) 1 (fun _ => 1) (Real.pi / 2) (fun _ => -1) 0).1 hpoly
  simp [rejected, realize, Real.sin_pi_div_two] at hh

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨ULift.{u} Unit, inferInstance, fun _ => 1⟩, fun _ => 0, fun _ => 1, ?_⟩
  simp [actual, realize, dot]

def family : Registration arena.{u} (type_of% (@ray_equations.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ray_equations.{u}, rejected, rejected_law⟩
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
      (@ray_equations.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles.ray_equations.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles.RayEquations.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x =>
    letI : Fintype p.1 := p.2.1
    dot p.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles
    definition := none
    coordinates := #[0, 1, 3, 4]
    readouts := #[{ path := #["body", "body", "body", "body", "body", "body", "body",
                    "arg", "fn", "arg", "fn", "arg"]
                    stateBinder := 1
                    functionOperand := false
                    stateOperand := some #["arg"]
                    booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end RayEquations

end

end Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles
