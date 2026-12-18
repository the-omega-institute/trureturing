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
field; replacing it by `a ↦ 1 * a` is refuted at the empty word with `P = Q = 1`, where the
reading `2` would equal `1`. The registration of `one_le_aeval_backPair_div_and_nonneg` reads
the bound `0` of the hypothesis `0 ≤ P(w) / Q(w)` as the truth value of `0 ≤ a` at the ratio
`a`; the bound `-1` is refuted at `w = 1`, `(P, Q) = (-1, 2)`, `l = [false]`, where the ratio is
`-1 / 2`, the image denominator is `2 + 2 * (-1) = 0` and the quotient `0 / 2 = 0` is below `1`.
The registration of `back_eq_back_iff` reads the bound `0` of the hypothesis `0 ≤ ρ` as the
truth value of `0 ≤ ρ`; the bound `-1` is refuted at `ρ = -7/8`, `w = 4`, `l = [true, true]`,
`l' = [false, true]`, where both readings are `-4`, the words differ, they differ after dropping
their last letters and `ρ ≠ 0`. -/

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

/-- The rationals in an arbitrary universe, with their order. -/
private abbrev Qv := ULift.{v} ℚ
private instance : IsStrictOrderedRing Qv.{v} :=
  Function.Injective.isStrictOrderedRing (R := ℚ) ULift.down rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl

/-- The identity algebra between two universe lifts of the rationals. -/
private abbrev liftAlgebra : Algebra (ULift.{u} ℚ) Qv.{v} :=
  (ULift.ringEquiv.symm.toRingHom.comp ULift.ringEquiv.toRingHom).toAlgebra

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

/-- Parameter: a field `F` with its field structure. State: the value `a = P_l(w)`.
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
  Law r := ∀ {R : Type u} {F : Type v} [CommSemiring R] [field : Field F] [Algebra R F] {w : F}
    {P Q : R[X]} {l : List Bool},
    (∀ l' : List Bool, l' <:+ l → l' ≠ l → aeval w (backPair l' (P, Q)).2 ≠ 0) →
    back w (2 * aeval w P / aeval w Q) l =
      r.readout () ⟨F, field⟩ (aeval w (backPair l (P, Q)).1) / aeval w (backPair l (P, Q)).2

/-- With the factor `1`, the empty word with `P = Q = 1` over `ℚ` reads `2` on the left and
`1 * 1 / 1 = 1` on the right. -/
theorem rejected_law : ¬ arena.{u, v}.Law rejected.{v} := by
  intro h
  let _ : Algebra (ULift.{u} ℚ) Qv.{v} := liftAlgebra
  have h1 := h (R := ULift.{u} ℚ) (F := Qv.{v}) (w := 0) (P := 1) (Q := 1) (l := [])
    (fun l' hl' hne => absurd (List.suffix_nil.1 hl') hne)
  simp only [rejected, realize, back, backPair, map_one, div_one, mul_one] at h1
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
        "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Factor

/-! ### `one_le_aeval_backPair_div_and_nonneg`: the bound `0` of the seed ratio -/

namespace Bound

/-- Parameter: the coefficient semiring `R` and the ordered field `F` with the structures that
the hypothesis `0 ≤ P(w) / Q(w)` uses. State: the seed ratio `a = P(w) / Q(w)`. Observation:
the truth value of `0 ≤ a`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    ((R : Type u) × (F : Type v) × (_ : CommSemiring R) × (_ : Field F) × (_ : LinearOrder F) ×
      Algebra R F)
    (fun p => p.2.1) (fun _ => Bool)

/-- The bound `0` of the hypothesis. -/
def actual : Realization family.{u, v} :=
  realize family
    (fun _ p a => letI := p.2.2.2.1; letI := p.2.2.2.2.1; decide (0 ≤ a)) (fun e => nomatch e)

/-- The bound `0` replaced by `-1`. -/
private def rejected : Realization family.{u, v} :=
  realize family
    (fun _ p a => letI := p.2.2.2.1; letI := p.2.2.2.2.1; decide (-1 ≤ a)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family.{u, v}
  Law r := ∀ {R : Type u} {F : Type v} [semiring : CommSemiring R] [field : Field F]
    [order : LinearOrder F] [IsStrictOrderedRing F] [algebra : Algebra R F] {w : F}
    {P Q : R[X]} {l : List Bool},
    (0 ≤ w ∨ true ∉ l) → aeval w Q ≠ 0 →
    r.readout () ⟨R, F, semiring, field, order, algebra⟩ (aeval w P / aeval w Q) = true →
    1 ≤ aeval w (backPair l (P, Q)).2 / aeval w Q ∧
      0 ≤ aeval w (backPair l (P, Q)).1 / aeval w (backPair l (P, Q)).2

/-- With the bound `-1`, over `ℚ` at `w = 1` the constant seed `(P, Q) = (-1, 2)` has ratio
`-1 / 2 ≥ -1`, and the word `[false]` sends it to `(2, 2 + 2 * (-1))` with denominator `0`, so
the quotient by the seed denominator is `0 / 2 = 0 < 1`. -/
theorem rejected_law : ¬ arena.{u, v}.Law rejected.{u, v} := by
  intro h
  let _ : Algebra (ULift.{u} ℚ) Qv.{v} := liftAlgebra
  have h1 := (h (R := ULift.{u} ℚ) (F := Qv.{v}) (w := 1) (P := -1) (Q := 2) (l := [false])
    (Or.inl zero_le_one) (by simp only [map_ofNat]; norm_num)
    (by simp only [rejected, realize, map_neg, map_one, map_ofNat, decide_eq_true_eq]; norm_num)).1
  simp only [backPair, map_add, map_mul, map_neg, map_one, map_ofNat] at h1
  norm_num at h1

/-- The ratios `0` and `-1` give the truth values `true` and `false`. -/
private theorem dependence : ObservationalDependence family.{u, v} actual.{u, v} := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, Qv.{v}, inferInstance, inferInstance, inferInstance, liftAlgebra⟩,
    0, -1, ?_⟩
  change decide ((0 : Qv.{v}) ≤ 0) ≠ decide ((0 : Qv.{v}) ≤ -1)
  norm_num

def source : Registration arena.{u, v} (type_of% @one_le_aeval_backPair_div_and_nonneg.{u, v}) where
  actual := actual
  bridge := by simp only [actual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [arena, actual, realize, decide_eq_true_eq] using
      @one_le_aeval_backPair_div_and_nonneg.{u, v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@one_le_aeval_backPair_div_and_nonneg.{u, v}) (Realization family.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords.one_le_aeval_backPair_div_and_nonneg.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords.Bound.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family.{u, v}
    (fun _ p a => letI := p.2.2.2.1; letI := p.2.2.2.2.1; decide (0 ≤ a)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Bound

/-! ### `back_eq_back_iff`: the bound `0` of the hypothesis on the start -/

namespace Start

/-- Parameter: an ordered field `F` with its field structure and its order. State: the start
`ρ`. Observation: the truth value of the hypothesis `0 ≤ ρ`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ((F : Type v) × (_ : Field F) × LinearOrder F)
    (fun p => p.1) (fun _ => Bool)

/-- The bound `0` of the hypothesis. -/
def actual : Realization family.{v} :=
  realize family (fun _ p ρ => letI := p.2.1; letI := p.2.2; decide (0 ≤ ρ))
    (fun e => nomatch e)

/-- The bound `0` replaced by `-1`. -/
private def rejected : Realization family.{v} :=
  realize family (fun _ p ρ => letI := p.2.1; letI := p.2.2; decide (-1 ≤ ρ))
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := family.{v}
  Law r := ∀ {F : Type v} [field : Field F] [order : LinearOrder F] [IsStrictOrderedRing F]
    {w ρ : F}, r.readout () ⟨F, field, order⟩ ρ = true → ∀ {l l' : List Bool},
    l.length = l'.length → (0 < w ∨ true ∉ l) → (0 < w ∨ true ∉ l') →
    (back w ρ l = back w ρ l' ↔ l = l' ∨ (ρ = 0 ∧ l.dropLast = l'.dropLast))

/-- With the bound `-1`, over `ℚ` at `ρ = -7/8` and `w = 4` the tail `[true]` reads
`2 + 4 * (-7/8) = -3/2`, and the words `[true, true]` and `[false, true]` both read `-4`
(`2 + 4 * (-3/2)` and `2 / (1 - 3/2)`), while they differ, they differ after dropping their last
letters and `ρ ≠ 0`. -/
theorem rejected_law : ¬ arena.Law rejected.{v} := by
  intro h
  have h1 := (h (F := Qv.{v}) (w := 4) (ρ := -7 / 8)
    (by simp only [rejected, realize, decide_eq_true_eq]; norm_num) (l := [true, true])
    (l' := [false, true]) rfl (Or.inl (by norm_num)) (Or.inl (by norm_num))).1
  have he : back (4 : Qv.{v}) (-7 / 8) [true, true] = back (4 : Qv.{v}) (-7 / 8) [false, true] := by
    simp only [back]
    norm_num
  rcases h1 he with h2 | ⟨h2, -⟩
  · simp at h2
  · norm_num at h2

/-- The starts `0` and `-1` give the truth values `true` and `false`. -/
private theorem dependence : ObservationalDependence family.{v} actual.{v} := by
  intro _
  refine ⟨⟨Qv.{v}, inferInstance, inferInstance⟩, 0, -1, ?_⟩
  change decide ((0 : Qv.{v}) ≤ 0) ≠ decide ((0 : Qv.{v}) ≤ -1)
  norm_num

def source : Registration arena.{v} (type_of% @back_eq_back_iff.{v}) where
  actual := actual
  bridge := by simp only [actual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [arena, actual, realize, decide_eq_true_eq] using
      @back_eq_back_iff.{v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@back_eq_back_iff.{v}) (Realization family.{v}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords.back_eq_back_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords.Start.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{v}⟩
  objectArena := .source ⟨arena.{v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{v} ⟨source.{v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family.{v}
    (fun _ p ρ => letI := p.2.1; letI := p.2.2; decide (0 ≤ ρ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Start

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords

end
