import D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Source-realized audits of the mirror conjugate disc module. Each registration reads one quantity
that a hypothesis or the conclusion constrains: the image `σ t₀` of the start under the embedding,
the two-disc union as a function of the radius `r`, the norm of a point of that union, the bound
that a rational start must exceed, the multiplier `ρ * exp (-φ * I)` of the explicit two-disc
condition, the real start `q` as it enters the mirror-line orbit, the reading `mirrorStep lam`
itself, the one-disc union as a function of `τ`, the real conjugate `-a`, the real part of the
conjugate `σ lam`, and the norm of `τ` in the explicit one-disc condition. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField Complex Metric Polynomial
open scoped Real

universe u v

/-! ### Shared instances -/

/-- The inclusion of `ℚ⟮lam⟯` in `ℂ`. -/
private def inclC (lam : ℝ) : ℚ⟮lam⟯ →+* ℂ := (algebraMap ℝ ℂ).comp (ℚ⟮lam⟯).val.toRingHom

private theorem inclC_gen (lam : ℝ) : inclC lam (AdjoinSimple.gen ℚ lam) = (lam : ℂ) := by
  simp [inclC]

/-- With `τ = 0` every step after the first lands on `2`. -/
private theorem iter_zero_mul (k : ℕ) (x : ℂ) : (fun s : ℂ => 0 * s + 2)^[k + 1] x = 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih]; simp

private theorem oneDisc_zero : OneDisc 0 := by
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [iter_zero_mul]
  simp

private theorem twoDisc_zero : TwoDisc 0 (1 / 2) (1 / 2) := by
  intro k
  cases k with
  | zero => norm_num
  | succ k =>
    rw [iter_zero_mul, iter_zero_mul]
    norm_num

/-- `h^[k] 1 = 3 * 2 ^ k - 2` for `τ = 2`. -/
private theorem iter_two (k : ℕ) :
    (fun s : ℂ => 2 * s + 2)^[k] 1 = ((3 * 2 ^ k - 2 : ℝ) : ℂ) := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring

private theorem oneDisc_two : OneDisc 2 := by
  intro k hk
  rw [iter_two, Complex.ofReal_re, Complex.norm_ofNat]
  have : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  linarith

/-- `OneDisc (-2)` fails at `k = 1`. -/
private theorem not_oneDisc_neg_two : ¬ OneDisc (-2) := by
  intro h
  have := h 1 le_rfl
  norm_num at this

/-- `10` fails the right-hand side of the classification. -/
private theorem rhs_ten : ¬ ((10 : ℚ) = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * ((10 : ℚ) - 1) = 10 + 2) := by
  rintro (h | ⟨k, hk⟩)
  · norm_num at h
  · have h1 : (3 * (-2 : ℤ) ^ k : ℚ) = 1 := by push_cast; linarith
    have h2 : (3 * (-2 : ℤ) ^ k) = 1 := by exact_mod_cast h1
    have := congrArg (· % 3) h2
    simp at this

/-! ### `twoDiscSet_invariant`: the two-disc union as a function of the radius -/

namespace Invariant

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℂ, ℝ) (fun _ => ℝ) (fun _ => Set ℂ)

/-- The two-disc union read at `(τ, d)` and the radius. -/
def actual : Realization family :=
  realize family (fun _ p r => twoDiscSet p.1 p.2 r) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => (∅ : Set ℂ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (τ : ℂ) {d r : ℝ}, d < 1 → 0 < r → TwoDisc τ d r →
    (1 : ℂ) ∈ R.readout () ⟨τ, d⟩ r ∧ (2 : ℂ) ∈ twoDiscSet τ d r ∧
      (-1 : ℂ) ∉ twoDiscSet τ d r ∧
      (∀ s ∈ twoDiscSet τ d r, τ * s + 2 ∈ twoDiscSet τ d r) ∧
      (∀ s ∈ twoDiscSet τ d r, 2 / (s + 1) ∈ twoDiscSet τ d r)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨h1, -⟩ := h 0 (d := 1 / 2) (r := 1 / 2) (by norm_num) (by norm_num) twoDisc_zero
  simp [rejected, realize] at h1

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨0, 1 / 2⟩, 10, 1, fun h => ?_⟩
  change twoDiscSet 0 (1 / 2) 10 = twoDiscSet 0 (1 / 2) 1 at h
  have hm : (-5 : ℂ) ∈ twoDiscSet 0 (1 / 2) 10 := by
    refine Set.mem_iUnion.mpr ⟨0, Or.inr ?_⟩
    rw [mem_ball, dist_eq_norm]
    norm_num
  rw [h] at hm
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hm
  cases k with
  | zero =>
    rcases hk with hk | hk <;> rw [mem_ball, dist_eq_norm] at hk <;> norm_num at hk
  | succ k =>
    rcases hk with hk | hk <;> rw [mem_ball] at hk <;> simp at hk <;>
      exact absurd hk (not_lt.2 dist_nonneg)

def source : Registration arena (type_of% @twoDiscSet_invariant) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @twoDiscSet_invariant,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twoDiscSet_invariant) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.twoDiscSet_invariant.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.Invariant.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Invariant

/-! ### `norm_lt_of_mem_twoDiscSet`: the norm of a point of the two-disc union -/

namespace Bound

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

/-- The norm of the point. -/
def actual : Realization family :=
  realize family (fun _ _ s => ‖s‖) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => (100 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (τ : ℂ) {d r : ℝ}, ‖τ‖ ≤ 1 → τ ≠ 1 → ∀ {s : ℂ}, s ∈ twoDiscSet τ d r →
    R.readout () () s < 4 / ‖1 - τ‖ + max (2 * (1 / (1 - d))) r

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hs : (1 : ℂ) ∈ twoDiscSet 0 (1 / 2) (1 / 2) := by
    refine Set.mem_iUnion.mpr ⟨0, Or.inl ?_⟩
    rw [mem_ball, dist_eq_norm]
    norm_num
  have := h 0 (by simp) zero_ne_one hs
  norm_num [rejected, realize] at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change ‖(0 : ℂ)‖ ≠ ‖(1 : ℂ)‖
  simp

def source : Registration arena (type_of% @norm_lt_of_mem_twoDiscSet) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @norm_lt_of_mem_twoDiscSet,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@norm_lt_of_mem_twoDiscSet) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.norm_lt_of_mem_twoDiscSet.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.Bound.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Bound

/-! ### `mirrorStep_iterate_ne_of_twoDisc`: the bound a rational start must exceed -/

namespace Large

/-- Parameters: the multiplier, the embedding and `d`. State: the radius `r`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ lam : ℝ, Σ _ : ℚ⟮lam⟯ →+* ℂ, ℝ)
    (fun _ => ℝ) (fun _ => ℝ)

/-- The bound read at the parameters and the radius. -/
def actual : Realization family :=
  realize family (fun _ p r =>
    4 / ‖1 - (p.2.1 (AdjoinSimple.gen ℚ p.1))⁻¹‖ + max (2 * (1 / (1 - p.2.2))) r)
    (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => (-1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ) {d r : ℝ}, d < 1 → 0 < r →
    TwoDisc (σ (AdjoinSimple.gen ℚ lam))⁻¹ d r → ‖(σ (AdjoinSimple.gen ℚ lam))⁻¹‖ ≤ 1 →
    (σ (AdjoinSimple.gen ℚ lam))⁻¹ ≠ 1 → ∀ {q : ℚ}, R.readout () ⟨lam, σ, d⟩ r ≤ q →
    ∀ (n : ℕ), (mirrorStep lam)^[n] (q : ℝ) ≠ 1 ∧ (mirrorStep lam)^[n] (q : ℝ) ≠ 2

private theorem tau_zero : (inclC 0 (AdjoinSimple.gen ℚ (0 : ℝ)))⁻¹ = 0 := by
  rw [inclC_gen]; simp

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := h (inclC 0) (d := 1 / 2) (r := 1 / 2) (by norm_num) (by norm_num)
    (by rw [tau_zero]; exact twoDisc_zero) (by rw [tau_zero]; simp)
    (by rw [tau_zero]; exact zero_ne_one) (q := 1) (by norm_num [rejected, realize]) 0
  exact this.1 (by simp)

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨0, inclC 0, 1 / 2⟩, 0, 100, ?_⟩
  change 4 / ‖1 - (inclC 0 (AdjoinSimple.gen ℚ (0 : ℝ)))⁻¹‖ + max (2 * (1 / (1 - 1 / 2))) 0 ≠
    4 / ‖1 - (inclC 0 (AdjoinSimple.gen ℚ (0 : ℝ)))⁻¹‖ + max (2 * (1 / (1 - 1 / 2))) 100
  rw [tau_zero]
  norm_num

def source : Registration arena (type_of% @mirrorStep_iterate_ne_of_twoDisc) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @mirrorStep_iterate_ne_of_twoDisc,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_iterate_ne_of_twoDisc) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.mirrorStep_iterate_ne_of_twoDisc.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.Large.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Large

/-! ### `oneDisc_invariant`: the one-disc union as a function of `τ` -/

namespace OneInvariant

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℂ) (fun _ => Set ℂ)

/-- The union of the closed discs read at `τ`. -/
def actual : Realization family :=
  realize family (fun _ _ τ => ⋃ k : ℕ, closedBall ((fun s : ℂ => τ * s + 2)^[k] 1) (‖τ‖ ^ k))
    (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => (∅ : Set ℂ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (τ : ℂ), OneDisc τ → ∀ {U : Set ℂ}, U = R.readout () () τ →
    (1 : ℂ) ∈ U ∧ (2 : ℂ) ∈ U ∧ (∀ s ∈ U, τ * s + 2 ∈ U) ∧ (∀ s ∈ U, 2 / (s + 1) ∈ U) ∧
      ∀ s ∈ U, 0 < s.re ∨ s = 0

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := (h 0 oneDisc_zero (U := ∅) (by simp [rejected, realize])).1
  simp at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  change (⋃ k : ℕ, closedBall ((fun s : ℂ => 0 * s + 2)^[k] 1) (‖(0 : ℂ)‖ ^ k)) =
    ⋃ k : ℕ, closedBall ((fun s : ℂ => 1 * s + 2)^[k] 1) (‖(1 : ℂ)‖ ^ k) at h
  have hm : (3 : ℂ) ∈ ⋃ k : ℕ, closedBall ((fun s : ℂ => 1 * s + 2)^[k] 1) (‖(1 : ℂ)‖ ^ k) := by
    refine Set.mem_iUnion.mpr ⟨1, ?_⟩
    rw [mem_closedBall, dist_eq_norm]
    norm_num
  rw [← h] at hm
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hm
  rw [mem_closedBall, dist_eq_norm] at hk
  cases k with
  | zero => norm_num at hk
  | succ k => rw [iter_zero_mul] at hk; norm_num at hk

def source : Registration arena (type_of% @oneDisc_invariant) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @oneDisc_invariant,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@oneDisc_invariant) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.oneDisc_invariant.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.OneInvariant.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OneInvariant

/-! ### `mirrorStep_hits_iff_of_oneDisc`: the real start -/

namespace OneDiscHits

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℚ) (fun _ => ℝ)

/-- The rational start as a real number. -/
def actual : Realization family :=
  realize family (fun _ _ q => (q : ℝ)) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => (1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ), OneDisc (σ (AdjoinSimple.gen ℚ lam))⁻¹ →
    (σ (AdjoinSimple.gen ℚ lam)).re ≤ 0 → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (R.readout () () q) = 1 ∨
      (mirrorStep lam)^[n] (q : ℝ) = 2) ↔ q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hτ : (inclC 0 (AdjoinSimple.gen ℚ (0 : ℝ)))⁻¹ = 0 := by rw [inclC_gen]; simp
  exact rhs_ten ((h (inclC 0) (by rw [hτ]; exact oneDisc_zero) (by rw [inclC_gen]; simp)
    10).1 ⟨0, Or.inl (by simp [rejected, realize])⟩)

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change ((0 : ℚ) : ℝ) ≠ ((1 : ℚ) : ℝ)
  norm_num

def source : Registration arena (type_of% @mirrorStep_hits_iff_of_oneDisc) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @mirrorStep_hits_iff_of_oneDisc,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_oneDisc) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.mirrorStep_hits_iff_of_oneDisc.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.OneDiscHits.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "fn", "arg",
        "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OneDiscHits

/-! ### `oneDisc_neg_real`: the real conjugate `-a` -/

namespace NegReal

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℂ)

/-- The complex number `-a`. -/
def actual : Realization family :=
  realize family (fun _ _ a => ((-a : ℝ) : ℂ)) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => ((-1 : ℝ) : ℂ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {a : ℝ}, 0 ≤ a → a < 1 → OneDisc (R.readout () () a)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := h (a := 0) le_rfl one_pos 1 le_rfl
  simp [rejected, realize] at this
  norm_num at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change ((-(0 : ℝ) : ℝ) : ℂ) ≠ ((-(1 : ℝ) : ℝ) : ℂ)
  norm_num

def source : Registration arena (type_of% @oneDisc_neg_real) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @oneDisc_neg_real,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@oneDisc_neg_real) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.oneDisc_neg_real.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.NegReal.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NegReal

/-! ### `oneDisc_of_norm_le_half`: the norm of `τ` -/

namespace HalfNorm

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

/-- The norm of `τ`. -/
def actual : Realization family :=
  realize family (fun _ _ τ => ‖τ‖) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (τ : ℂ), R.readout () () τ ≤ 1 / 2 → OneDisc τ

theorem rejected_law : ¬ arena.Law rejected :=
  fun h => not_oneDisc_neg_two (h (-2) (by simp [rejected, realize]))

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change ‖(0 : ℂ)‖ ≠ ‖(1 : ℂ)‖
  simp

def source : Registration arena (type_of% @oneDisc_of_norm_le_half) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @oneDisc_of_norm_le_half,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@oneDisc_of_norm_le_half) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.oneDisc_of_norm_le_half.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.HalfNorm.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HalfNorm

/-! ### An explicit multiplier near `1`: `ρ = 19 / 20`, `φ = π / 60` -/

private theorem floor_twenty : ⌊π / (3 * (π / 60))⌋₊ = 20 := by
  have : π / (3 * (π / 60)) = 20 := by field_simp; ring
  rw [this]
  exact Nat.floor_ofNat 20

private theorem near_N1 :
    ((⌊π / (3 * (π / 60))⌋₊ : ℝ) + 1) * (19 / 20 : ℝ) ^ ⌊π / (3 * (π / 60))⌋₊ ≥ 7 := by
  rw [floor_twenty]
  norm_num

private theorem exp_near : exp (-((π / 60 : ℝ) : ℂ) * I) = exp (I * ((-(π / 60) : ℝ) : ℂ)) := by
  congr 1; push_cast; ring

private theorem norm_one_sub_near_le :
    ‖1 - ((19 / 20 : ℝ) : ℂ) * exp (-((π / 60 : ℝ) : ℂ) * I)‖ ≤ 1 / 8 := by
  have hsplit : 1 - ((19 / 20 : ℝ) : ℂ) * exp (-((π / 60 : ℝ) : ℂ) * I) =
      ((1 / 20 : ℝ) : ℂ) - ((19 / 20 : ℝ) : ℂ) * (exp (-((π / 60 : ℝ) : ℂ) * I) - 1) := by
    push_cast; ring
  have he : ‖exp (-((π / 60 : ℝ) : ℂ) * I) - 1‖ ≤ π / 60 := by
    rw [exp_near]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20), abs_of_pos (by norm_num : (0 : ℝ) < 19 / 20)]
  nlinarith [Real.pi_le_four]

private theorem norm_one_sub_near_ge :
    1 / 20 ≤ ‖1 - ((19 / 20 : ℝ) : ℂ) * exp (-((π / 60 : ℝ) : ℂ) * I)‖ := by
  have hn : ‖((19 / 20 : ℝ) : ℂ) * exp (-((π / 60 : ℝ) : ℂ) * I)‖ = 19 / 20 := by
    have : -((π / 60 : ℝ) : ℂ) * I = ((-(π / 60) : ℝ) : ℂ) * I := by push_cast; ring
    rw [norm_mul, this, norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 19 / 20), mul_one]
  have := norm_sub_norm_le (1 : ℂ) (((19 / 20 : ℝ) : ℂ) * exp (-((π / 60 : ℝ) : ℂ) * I))
  rw [hn, norm_one] at this
  linarith

private theorem near_N2 :
    ‖2 / (1 - ((19 / 20 : ℝ) : ℂ) * exp (-((π / 60 : ℝ) : ℂ) * I))‖ *
      (1 - (19 / 20 : ℝ) ^ (π / (2 * (π / 60)))) ≥ 9 := by
  have h30 : π / (2 * (π / 60)) = ((30 : ℕ) : ℝ) := by field_simp; norm_num
  rw [h30, Real.rpow_natCast, norm_div, Complex.norm_ofNat]
  have hle := norm_one_sub_near_le
  have hge := norm_one_sub_near_ge
  have hpos : 0 < ‖1 - ((19 / 20 : ℝ) : ℂ) * exp (-((π / 60 : ℝ) : ℂ) * I)‖ := by linarith
  have h16 : 16 ≤ 2 / ‖1 - ((19 / 20 : ℝ) : ℂ) * exp (-((π / 60 : ℝ) : ℂ) * I)‖ := by
    rw [le_div_iff₀ hpos]; linarith
  have hp : (3 / 4 : ℝ) ≤ 1 - (19 / 20 : ℝ) ^ 30 := by norm_num
  nlinarith

/-- `TwoDisc (-2)` fails at `k = 1`. -/
private theorem not_twoDisc_neg_two : ¬ TwoDisc (-2) (1 / 2) (1 / 2) := by
  intro h
  have := (h 1).1
  norm_num at this

/-- With multiplier `1` the corner steps descend from `2 + 2 m` to `2`. -/
private theorem iterate_one_even (m : ℕ) : (mirrorStep 1)^[m] (2 + 2 * m) = 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have : mirrorStep 1 (2 + 2 * ((m + 1 : ℕ) : ℝ)) = 2 + 2 * (m : ℝ) := by
      have h2 : (2 : ℝ) < 2 + 2 * ((m + 1 : ℕ) : ℝ) := by
        push_cast; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
      simp only [mirrorStep, h2, ↓reduceIte]
      push_cast; ring
    rw [this, ih]

/-! ### `twoDisc_of_near_one`: the multiplier `ρ * exp (-φ * I)` -/

namespace NearOne

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ℝ (fun _ => ℝ) (fun _ => ℂ)

/-- The multiplier read at `ρ` and the angle `φ`. -/
def actual : Realization family :=
  realize family (fun _ ρ φ => (ρ : ℂ) * exp (-(φ : ℂ) * I)) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => (-2 : ℂ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (ρ φ : ℝ), 0 < ρ → ρ < 1 → 0 < φ →
    ((⌊π / (3 * φ)⌋₊ : ℝ) + 1) * ρ ^ ⌊π / (3 * φ)⌋₊ ≥ 7 →
    ‖2 / (1 - (ρ : ℂ) * exp (-(φ : ℂ) * I))‖ * (1 - ρ ^ (π / (2 * φ))) ≥ 9 →
    TwoDisc (R.readout () ρ φ) (1 / 2) (1 / 2)

theorem rejected_law : ¬ arena.Law rejected :=
  fun h => not_twoDisc_neg_two (h (19 / 20) (π / 60) (by norm_num) (by norm_num)
    (by positivity) near_N1 near_N2)

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨1, 0, π, ?_⟩
  change ((1 : ℝ) : ℂ) * exp (-((0 : ℝ) : ℂ) * I) ≠ ((1 : ℝ) : ℂ) * exp (-((π : ℝ) : ℂ) * I)
  rw [neg_mul, neg_mul, Complex.exp_neg, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

def source : Registration arena (type_of% @twoDisc_of_near_one) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @twoDisc_of_near_one,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twoDisc_of_near_one) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.twoDisc_of_near_one.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.NearOne.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NearOne

/-! ### `mirrorStep_iterate_ne_of_near_one`: the multiplier in the first alternative -/

namespace NearOneHits

/-- Parameters: the multiplier, the embedding and `ρ`. State: the angle `φ`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ lam : ℝ, Σ _ : ℚ⟮lam⟯ →+* ℂ, ℝ)
    (fun _ => ℝ) (fun _ => ℂ)

/-- The multiplier `ρ * exp (-φ * I)` of the first alternative. -/
def actual : Realization family :=
  realize family (fun _ p φ => (p.2.2 : ℂ) * exp (-(φ : ℂ) * I)) (fun e => nomatch e)

/-- The inverse conjugate itself, which makes the first alternative hold trivially. -/
private def rejected : Realization family :=
  realize family (fun _ p _ => (p.2.1 (AdjoinSimple.gen ℚ p.1))⁻¹) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ) (ρ φ : ℝ),
    ((σ (AdjoinSimple.gen ℚ lam))⁻¹ = R.readout () ⟨lam, σ, ρ⟩ φ ∨
      (σ (AdjoinSimple.gen ℚ lam))⁻¹ = (ρ : ℂ) * exp ((φ : ℂ) * I)) →
    0 < ρ → ρ < 1 → 0 < φ →
    ((⌊π / (3 * φ)⌋₊ : ℝ) + 1) * ρ ^ ⌊π / (3 * φ)⌋₊ ≥ 7 →
    ‖2 / (1 - (ρ : ℂ) * exp (-(φ : ℂ) * I))‖ * (1 - ρ ^ (π / (2 * φ))) ≥ 9 →
    ∀ {q : ℚ}, 4 / ‖1 - (ρ : ℂ) * exp (-(φ : ℂ) * I)‖ + 4 ≤ q → ∀ (n : ℕ),
    (mirrorStep lam)^[n] (q : ℝ) ≠ 1 ∧ (mirrorStep lam)^[n] (q : ℝ) ≠ 2

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hge := norm_one_sub_near_ge
  have hpos : 0 < ‖1 - ((19 / 20 : ℝ) : ℂ) * exp (-((π / 60 : ℝ) : ℂ) * I)‖ := by linarith
  have hq : 4 / ‖1 - ((19 / 20 : ℝ) : ℂ) * exp (-((π / 60 : ℝ) : ℂ) * I)‖ + 4 ≤
      (((100 : ℚ)) : ℝ) := by
    have : 4 / ‖1 - ((19 / 20 : ℝ) : ℂ) * exp (-((π / 60 : ℝ) : ℂ) * I)‖ ≤ 80 := by
      rw [div_le_iff₀ hpos]; linarith
    rw [show (((100 : ℚ)) : ℝ) = 100 by norm_num]
    linarith
  have := h (inclC 1) (19 / 20) (π / 60) (Or.inl rfl) (by norm_num) (by norm_num)
    (by positivity) near_N1 near_N2 hq 49
  refine this.2 ?_
  have h100 : (((100 : ℚ)) : ℝ) = 2 + 2 * ((49 : ℕ) : ℝ) := by norm_num
  rw [h100, iterate_one_even]

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨0, inclC 0, 1⟩, 0, π, ?_⟩
  change ((1 : ℝ) : ℂ) * exp (-((0 : ℝ) : ℂ) * I) ≠ ((1 : ℝ) : ℂ) * exp (-((π : ℝ) : ℂ) * I)
  rw [neg_mul, neg_mul, Complex.exp_neg, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

def source : Registration arena (type_of% @mirrorStep_iterate_ne_of_near_one) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @mirrorStep_iterate_ne_of_near_one,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_iterate_ne_of_near_one) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.mirrorStep_iterate_ne_of_near_one.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.NearOneHits.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NearOneHits

/-! ### `face_hits_iff_of_oneDisc`: the real part of the conjugate -/

/-- No rational number squares to `2`. -/
private theorem sq_ne_two (b : ℚ) : b ^ 2 ≠ 2 := by
  intro hb
  have h1 : ((|b| : ℚ) : ℝ) = √2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((|b| : ℚ) : ℝ))]
    congr 1
    push_cast
    rw [sq_abs]
    exact_mod_cast hb
  exact irrational_sqrt_two.ne_rat |b| h1.symm

private theorem aeval_sqrt_two : aeval (√2 : ℝ) (X ^ 2 - C (2 : ℚ)) = 0 := by
  simp

private theorem isIntegral_sqrt_two : IsIntegral ℚ (√2 : ℝ) :=
  ⟨X ^ 2 - C 2, monic_X_pow_sub_C _ two_ne_zero, by rw [← aeval_def]; exact aeval_sqrt_two⟩

private theorem minpoly_sqrt_two : minpoly ℚ (√2 : ℝ) = X ^ 2 - C 2 :=
  (minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime Nat.prime_two sq_ne_two)
    aeval_sqrt_two (monic_X_pow_sub_C _ two_ne_zero)).symm

private theorem neg_sqrt_two_mem : -((√2 : ℝ) : ℂ) ∈ (minpoly ℚ (√2 : ℝ)).aroots ℂ := by
  rw [mem_aroots]
  refine ⟨minpoly.ne_zero isIntegral_sqrt_two, ?_⟩
  rw [minpoly_sqrt_two]
  simp only [map_sub, map_pow, aeval_X, aeval_C, neg_sq]
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  simp

/-- The embedding of `ℚ⟮√2⟯` that sends `√2` to `-√2`. -/
private def conjSqrtTwo : ℚ⟮(√2 : ℝ)⟯ →+* ℂ :=
  ((algHomAdjoinIntegralEquiv ℚ (K := ℂ) isIntegral_sqrt_two).symm
    ⟨-((√2 : ℝ) : ℂ), neg_sqrt_two_mem⟩).toRingHom

private theorem conjSqrtTwo_gen :
    conjSqrtTwo (AdjoinSimple.gen ℚ (√2 : ℝ)) = -((√2 : ℝ) : ℂ) :=
  algHomAdjoinIntegralEquiv_symm_apply_gen ℚ isIntegral_sqrt_two _

namespace FaceHits

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ℝ (fun lam => ℚ⟮lam⟯ →+* ℂ) (fun _ => ℝ)

/-- The real part of `σ lam`. -/
def actual : Realization family :=
  realize family (fun _ lam σ => (σ (AdjoinSimple.gen ℚ lam)).re) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => (-1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ}, 0 < lam → ∀ (σ : ℚ⟮lam⟯ →+* ℂ),
    OneDisc (σ (AdjoinSimple.gen ℚ lam))⁻¹ → R.readout () lam σ ≤ 0 →
    ∀ {a b : ℝ}, 0 < a → 0 < b → (∃ q : ℚ, a / b = q) →
    ∀ {P : ℝ × ℝ × ℝ}, (P = (a, b, b) ∨ P = (b, a, b) ∨ P = (b, b, a)) →
    ((∃ n : ℕ, IsVertex ((faceStep (1 / lam))^[n] P) ∨ IsCentre ((faceStep (1 / lam))^[n] P)) ↔
      a = b ∨ ∃ k : ℕ, 4 * (-2) ^ k * (a - b) = a + 2 * b)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hτ : (inclC (1 / 2) (AdjoinSimple.gen ℚ (1 / 2 : ℝ)))⁻¹ = 2 := by
    rw [inclC_gen]; push_cast; norm_num
  have hc : IsCentre ((faceStep (1 / (1 / 2)))^[1] ((4 : ℝ), (1 : ℝ), (1 : ℝ))) := by
    simp only [Function.iterate_one, faceStep, IsCentre]
    norm_num
  have := (h (lam := 1 / 2) (by norm_num) (inclC (1 / 2)) (by rw [hτ]; exact oneDisc_two)
    (by norm_num [rejected, realize]) (a := 4) (b := 1) (by norm_num) (by norm_num)
    ⟨4, by norm_num⟩ (Or.inl rfl)).1 ⟨1, Or.inr hc⟩
  rcases this with h1 | ⟨k, hk⟩
  · norm_num at h1
  · have h1 : ((12 * (-2 : ℤ) ^ k : ℤ) : ℝ) = 6 := by push_cast; linarith
    have h2 : 12 * (-2 : ℤ) ^ k = 6 := by exact_mod_cast h1
    omega

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨√2, inclC √2, conjSqrtTwo, ?_⟩
  change (inclC √2 (AdjoinSimple.gen ℚ (√2 : ℝ))).re ≠
    (conjSqrtTwo (AdjoinSimple.gen ℚ (√2 : ℝ))).re
  rw [inclC_gen, conjSqrtTwo_gen, Complex.neg_re, Complex.ofReal_re]
  have : 0 < √2 := Real.sqrt_pos.2 two_pos
  intro h
  linarith

def source : Registration arena (type_of% @face_hits_iff_of_oneDisc) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @face_hits_iff_of_oneDisc,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@face_hits_iff_of_oneDisc) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.face_hits_iff_of_oneDisc.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.FaceHits.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FaceHits

/-! ### Fields in every universe -/

/-- The inclusion of `ℚ⟮lam⟯` in the real numbers of universe `u`. -/
private def upIncl (lam : ℝ) : ℚ⟮lam⟯ →+* ULift.{u} ℝ :=
  ULift.ringEquiv.symm.toRingHom.comp (ℚ⟮lam⟯).val.toRingHom

private theorem upIncl_down (lam : ℝ) (x : ℚ⟮lam⟯) : (upIncl.{u} lam x).down = (x : ℝ) := rfl

/-- The positive reals of universe `u`. -/
private def posSet : Set (ULift.{u} ℝ) := {x | 0 < x.down}

private theorem mem_posSet {x : ULift.{u} ℝ} : x ∈ posSet.{u} ↔ 0 < x.down := Iff.rfl

private theorem one_mem_posSet : (1 : ULift.{u} ℝ) ∈ posSet.{u} := by
  rw [mem_posSet, ULift.one_down]; exact one_pos

private theorem two_mem_posSet : (2 : ULift.{u} ℝ) ∈ posSet.{u} := by
  rw [mem_posSet]; show (0 : ℝ) < 2; exact two_pos

private theorem posSet_c (s : ULift.{u} ℝ) (hs : s ∈ posSet.{u}) : 2 / (s + 1) ∈ posSet.{u} := by
  rw [mem_posSet] at hs ⊢
  rw [ULift.div_down, ULift.add_down, ULift.one_down]
  show (0 : ℝ) < 2 / (s.down + 1)
  positivity

/-! ### `mirrorStep_hits_iff_of_ray`: the real start -/

namespace Ray

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℚ) (fun _ => ℝ)

/-- The rational start as a real number. -/
def actual : Realization family :=
  realize family (fun _ _ q => (q : ℝ)) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => (1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ} {L : Type u} [Field L] (σ : ℚ⟮lam⟯ →+* L) {U : Set L},
    (1 : L) ∈ U → (2 : L) ∈ U → (∀ s ∈ U, (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ U) →
    (∀ s ∈ U, 2 / (s + 1) ∈ U) →
    (∀ x : ℚ, 0 < x → σ (AdjoinSimple.gen ℚ lam) * (x : L) ∉ U) → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (R.readout () () q) = 1 ∨
      (mirrorStep lam)^[n] (q : ℝ) = 2) ↔ q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hg : upIncl.{u} 0 (AdjoinSimple.gen ℚ (0 : ℝ)) = 0 := by
    apply ULift.ext
    rw [upIncl_down, AdjoinSimple.coe_gen]
    rfl
  refine rhs_ten ((h (upIncl.{u} 0) (U := posSet.{u}) one_mem_posSet two_mem_posSet ?_ posSet_c ?_
    10).1 ⟨0, Or.inl (by simp [rejected, realize])⟩)
  · intro s _
    rw [hg, inv_zero, zero_mul, zero_add]
    exact two_mem_posSet
  · intro x _
    rw [hg, zero_mul, mem_posSet]
    exact lt_irrefl 0

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change ((0 : ℚ) : ℝ) ≠ ((1 : ℚ) : ℝ)
  norm_num

def source : Registration arena.{u} (type_of% @mirrorStep_hits_iff_of_ray.{u}) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @mirrorStep_hits_iff_of_ray.{u},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_ray.{u}) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.mirrorStep_hits_iff_of_ray.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.Ray.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "arg", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Ray

/-! ### `mirrorStep_iterate_ne_of_not_mem`: the image of the start -/

namespace NotMem

/-- Parameters: the multiplier, the field `L` with its structure and the embedding. State: the
start. Observation: its image under the embedding. -/
abbrev Params := Σ lam : ℝ, Σ L : Type u, Σ _ : Field L, ℚ⟮lam⟯ →+* L

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params.{u} (fun p => ℚ⟮p.1⟯) (fun p => p.2.1)

/-- The image of the start. -/
def actual : Realization family.{u} :=
  realize family (fun _ p t => letI := p.2.2.1; p.2.2.2 t) (fun e => nomatch e)

private def rejected : Realization family.{u} :=
  realize family (fun _ p _ => letI := p.2.2.1; (0 : p.2.1)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family.{u}
  Law R := ∀ {lam : ℝ} {L : Type u} [inst : Field L] (σ : ℚ⟮lam⟯ →+* L) {U : Set L},
    (1 : L) ∈ U → (2 : L) ∈ U → (∀ s ∈ U, (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ U) →
    (∀ s ∈ U, 2 / (s + 1) ∈ U) → ∀ {t₀ : ℚ⟮lam⟯}, R.readout () ⟨lam, L, inst, σ⟩ t₀ ∉ U →
    ∀ (n : ℕ), (mirrorStep lam)^[n] (t₀ : ℝ) ≠ 1 ∧ (mirrorStep lam)^[n] (t₀ : ℝ) ≠ 2

theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have hg : upIncl.{u} 1 (AdjoinSimple.gen ℚ (1 : ℝ)) = 1 := by
    apply ULift.ext
    rw [upIncl_down, AdjoinSimple.coe_gen]
    rfl
  have := h (upIncl.{u} 1) (U := posSet.{u}) one_mem_posSet two_mem_posSet ?_ posSet_c
    (t₀ := 1) ?_ 0
  · exact this.1 (by simp)
  · intro s hs
    rw [hg, inv_one, one_mul, mem_posSet, ULift.add_down]
    rw [mem_posSet] at hs
    show 0 < s.down + 2
    linarith
  · show ¬ (0 : ℝ) < 0
    exact lt_irrefl 0

private theorem dependence : ObservationalDependence family.{u} actual.{u} := by
  intro _
  refine ⟨⟨1, ULift.{u} ℝ, inferInstance, upIncl 1⟩, 0, 1, fun h => ?_⟩
  change upIncl.{u} 1 0 = upIncl 1 1 at h
  rw [map_zero, map_one] at h
  exact zero_ne_one h

def source : Registration arena.{u} (type_of% @mirrorStep_iterate_ne_of_not_mem.{u}) where
  actual := actual.{u}
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @mirrorStep_iterate_ne_of_not_mem.{u},
    rejected.{u}, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_iterate_ne_of_not_mem.{u}) (Realization family.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.mirrorStep_iterate_ne_of_not_mem.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.NotMem.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family.{u} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NotMem

/-! ### `mem_of_reflTransGen`: the image of the start of a chain -/

namespace Chain

set_option linter.checkUnivs false in
/-- Parameters: the two fields with their structures and the homomorphism. State: the start of
the chain. Observation: its image under the homomorphism. -/
abbrev Params := Σ K : Type u, Σ L : Type v, Σ _ : Field K, Σ _ : Field L, K →+* L

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params.{u, v} (fun p => p.1) (fun p => p.2.1)

/-- The image of the start. -/
def actual : Realization family.{u, v} :=
  realize family (fun _ p t => letI := p.2.2.1; letI := p.2.2.2.1; p.2.2.2.2 t)
    (fun e => nomatch e)

private def rejected : Realization family.{u, v} :=
  realize family (fun _ p _ => letI := p.2.2.2.1; (-1 : p.2.1)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family.{u, v}
  Law R := ∀ {K : Type u} {L : Type v} [instK : Field K] [instL : Field L], (2 : L) ≠ 0 →
    ∀ (σ : K →+* L) {lam : K}, lam ≠ 0 → ∀ {U : Set L},
    (∀ s ∈ U, (σ lam)⁻¹ * s + 2 ∈ U) → (∀ s ∈ U, 2 / (s + 1) ∈ U) → ∀ {t₀ t : K},
    Relation.ReflTransGen (fun x y : K => y = lam * (x - 2) ∨ y = 2 / x - 1) t₀ t →
    σ t ∈ U → R.readout () ⟨K, L, instK, instL, σ⟩ t₀ ∈ U

/-- The identity of `ℚ` between two universes. -/
private def liftQ : ULift.{u} ℚ →+* ULift.{v} ℚ :=
  ULift.ringEquiv.symm.toRingHom.comp ULift.ringEquiv.toRingHom

private theorem liftQ_down (x : ULift.{u} ℚ) : (liftQ.{u, v} x).down = x.down := rfl

theorem rejected_law : ¬ arena.{u, v}.Law rejected.{u, v} := by
  intro h
  have h2 : (2 : ULift.{v} ℚ) ≠ 0 := fun h0 => by
    have := congrArg ULift.down h0
    norm_num at this
  have := h (K := ULift.{u} ℚ) (L := ULift.{v} ℚ) h2 liftQ (lam := 1) one_ne_zero
    (U := {x | 0 ≤ x.down}) ?_ ?_ (t₀ := 0) (t := 0) Relation.ReflTransGen.refl ?_
  · change (0 : ℚ) ≤ -1 at this
    norm_num at this
  · intro s hs
    change (0 : ℚ) ≤ s.down at hs
    change (0 : ℚ) ≤ ((liftQ.{u, v} 1)⁻¹ * s + 2).down
    rw [map_one, inv_one, one_mul, ULift.add_down]
    change (0 : ℚ) ≤ s.down + 2
    linarith
  · intro s hs
    change (0 : ℚ) ≤ s.down at hs
    change (0 : ℚ) ≤ (2 / (s + 1)).down
    rw [ULift.div_down, ULift.add_down, ULift.one_down]
    change (0 : ℚ) ≤ 2 / (s.down + 1)
    positivity
  · change (0 : ℚ) ≤ (liftQ.{u, v} 0).down
    rw [map_zero]
    exact le_rfl

private theorem dependence : ObservationalDependence family.{u, v} actual.{u, v} := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, ULift.{v} ℚ, inferInstance, inferInstance, liftQ⟩, 0, 1, fun h => ?_⟩
  change liftQ.{u, v} 0 = liftQ.{u, v} 1 at h
  rw [map_zero, map_one] at h
  exact zero_ne_one h

def source : Registration arena.{u, v} (type_of% @mem_of_reflTransGen.{u, v}) where
  actual := actual.{u, v}
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @mem_of_reflTransGen.{u, v},
    rejected.{u, v}, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_of_reflTransGen.{u, v}) (Realization family.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.mem_of_reflTransGen.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.Chain.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family.{u, v} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Chain

/-! ### `mirrorStep_hits_iff_forall_iff`: the mirror-line reading -/

namespace Reduction

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

/-- The reading `mirrorStep lam` as a function of the multiplier. -/
def actual : Realization family :=
  realize family (fun _ _ lam => mirrorStep lam) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => fun _ : ℝ => (1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (lam : ℝ),
    (∀ q : ℚ, (∃ n : ℕ, (R.readout () () lam)^[n] (q : ℝ) = 1 ∨
        (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
        q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2) ↔
      ∀ x : ℚ, 0 < x → ∀ n : ℕ,
        (mirrorStep lam)^[n] (lam * (x : ℝ)) ≠ 1 ∧ (mirrorStep lam)^[n] (lam * (x : ℝ)) ≠ 2

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hR := (mirrorStep_hits_iff_forall_iff 0).1
    (fun q => mirrorStep_hits_iff (lam := 0) (Or.inl le_rfl) q)
  exact rhs_ten (((h 0).2 hR 10).1 ⟨1, Or.inl (by simp [rejected, realize])⟩)

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  change mirrorStep 0 = mirrorStep 1 at h
  have := congrFun h 3
  norm_num [mirrorStep] at this

def source : Registration arena (type_of% @mirrorStep_hits_iff_forall_iff) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @mirrorStep_hits_iff_forall_iff,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_forall_iff) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.mirrorStep_hits_iff_forall_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.Reduction.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "fn", "arg", "arg", "body", "fn", "arg", "fn",
        "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reduction

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
