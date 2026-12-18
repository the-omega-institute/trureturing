import D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Tactic.NormNum

/-! Source-realized audits of the backward words on the mirror line. The registration of
`mirrorStep_iterate_eq_back` reads the multiplier argument `lam⁻¹` of `back` as a function of
`lam`; reading `lam` instead is refuted at `lam = 2`, `x = 1`, `l = [true]`, `n = 1`, where the
reading `2 + 2 * 1 = 4` goes to `mirrorStep 2 4 = 4 ≠ 1`. The registration of `back_eq_backPair`
reads the factor `2` of the right side `2 * P_l(w) / Q_l(w)` as the map `a ↦ 2 * a` of the
ordered field; replacing it by `a ↦ 1 * a` is refuted at the empty word with `P = Q = 1`, where
the reading `2` would equal `1`. -/

set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial

universe u v

/-! ### `mirrorStep_iterate_eq_back`: the multiplier argument `lam⁻¹` of `back` -/

namespace Multiplier

/-- No parameter; the state is the multiplier `lam`, the observation is `lam⁻¹`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

/-- The multiplier argument `lam⁻¹` of `back`. -/
def actual : Realization family :=
  realize family (fun _ _ lam => lam⁻¹) (fun e => nomatch e)

/-- The multiplier argument replaced by `lam`. -/
private def rejected : Realization family :=
  realize family (fun _ _ lam => lam) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law r := ∀ {lam x : ℝ}, 0 ≤ x → ∀ (t : ℝ) (n : ℕ),
    ((∃ l : List Bool, l.length = n ∧ (0 < lam ∨ true ∉ l) ∧
        t = back (r.readout () () lam) x l) → (mirrorStep lam)^[n] t = x) ∧
    (x ≠ 0 ∨ lam ≠ 0 → (mirrorStep lam)^[n] t = x →
      ∃ l : List Bool, l.length = n ∧ (0 < lam ∨ true ∉ l) ∧
        t = back (r.readout () () lam) x l)

/-- With `lam` in place of `lam⁻¹`, at `lam = 2`, `x = 1` the word `[true]` reads
`2 + 2 * 1 = 4`, and `mirrorStep 2 4 = 2 * (4 - 2) = 4 ≠ 1`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 := (h (lam := 2) (x := 1) zero_le_one 4 1).1
    ⟨[true], rfl, Or.inl (by norm_num), by simp only [rejected, realize, back]; norm_num⟩
  simp only [Function.iterate_one, mirrorStep] at h1
  norm_num at h1

/-- The multipliers `1` and `2` give the arguments `1` and `1 / 2`. -/
private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 1, 2, ?_⟩
  change (1 : ℝ)⁻¹ ≠ (2 : ℝ)⁻¹
  norm_num

def source : Registration arena (type_of% @mirrorStep_iterate_eq_back) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @mirrorStep_iterate_eq_back,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_iterate_eq_back) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords.mirrorStep_iterate_eq_back.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords.Multiplier.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family (fun _ _ lam => lam⁻¹) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "domain", "arg", "body",
        "arg", "arg", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Multiplier

/-! ### `back_eq_backPair`: the factor `2` of the right side -/

namespace Factor

private abbrev Qv := ULift.{v} ℚ
private instance : IsStrictOrderedRing Qv.{v} :=
  Function.Injective.isStrictOrderedRing (R := ℚ) ULift.down rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl

/-- Parameter: an ordered field `F` with its field structure. State: the value `a = P_l(w)`.
Observation: the map `a ↦ 2 * a` of the right side `2 * P_l(w) / Q_l(w)`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ((F : Type v) × Field F) (fun p => p.1)
    (fun p => p.1)

/-- The factor `2` of the right side. -/
def actual : Realization family.{v} :=
  realize family (fun _ p a => letI := p.2; 2 * a) (fun e => nomatch e)

/-- The factor `2` replaced by `1`. -/
private def rejected : Realization family.{v} :=
  realize family (fun _ p a => letI := p.2; 1 * a) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family.{v}
  Law r := ∀ {R : Type u} {F : Type v} [CommRing R] [field : Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [Algebra R F] {w : F} {P Q : R[X]} {l : List Bool},
    (0 ≤ w ∨ true ∉ l) → aeval w Q ≠ 0 → 0 ≤ aeval w P / aeval w Q →
    aeval w (backPair l (P, Q)).2 ≠ 0 ∧
      0 ≤ aeval w (backPair l (P, Q)).1 / aeval w (backPair l (P, Q)).2 ∧
      back w (2 * aeval w P / aeval w Q) l =
        r.readout () ⟨F, field⟩ (aeval w (backPair l (P, Q)).1) / aeval w (backPair l (P, Q)).2

/-- With the factor `1`, the empty word with `P = Q = 1` over `ℚ` reads `2` on the left and
`1 * 1 / 1 = 1` on the right. -/
theorem rejected_law : ¬ arena.{u, v}.Law rejected.{v} := by
  intro h
  letI : Algebra (ULift.{u} ℚ) Qv.{v} :=
    (ULift.ringEquiv.symm.toRingHom.comp ULift.ringEquiv.toRingHom).toAlgebra
  have h1 := (h (R := ULift.{u} ℚ) (F := Qv.{v}) (w := 0) (P := 1) (Q := 1) (l := [])
    (Or.inl le_rfl) (by simp) (by simp)).2.2
  simp only [rejected, realize, back, backPair, map_one, div_one, mul_one, one_mul] at h1
  have h2 := congrArg ULift.down h1
  norm_num at h2

/-- The values `0` and `1` give `0` and `2`. -/
private theorem dependence : ObservationalDependence family.{v} actual.{v} := by
  intro _
  refine ⟨⟨Qv.{v}, inferInstance⟩, 0, 1, ?_⟩
  change (2 : Qv.{v}) * 0 ≠ 2 * 1
  intro h
  have h2 := congrArg ULift.down h
  norm_num at h2

def source : Registration arena.{u, v} (type_of% @back_eq_backPair.{u, v}) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @back_eq_backPair.{u, v},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@back_eq_backPair.{u, v}) (Realization family.{v}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords.back_eq_backPair.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords.Factor.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family.{v} (fun _ p a => letI := p.2; 2 * a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Factor

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords

end
