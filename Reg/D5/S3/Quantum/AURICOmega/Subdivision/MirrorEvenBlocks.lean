import D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks
import D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress

/-! Source-realized audits of the even-blocks module. Each registration reads one quantity of the
statement: the point reached after two inverse central steps, the backward reading of a word at a
point of the closed unit disc, the backward reading of a word at the multiplier `1 / lam`, and the
reading `mirrorStep lam` in the clause `= 1` of the hypothesis on the address. -/

set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

/-- An algebraic integer in `(0, 1)`, from the integer family. -/
private theorem exists_integral_unit_interval :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ IsIntegral ℤ lam := by
  obtain ⟨lam, h0, h1, hint, -⟩ :=
    _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.integer_family_main
      1 1 1 le_rfl le_rfl le_rfl 4 (by decide) (by norm_num) (by omega)
  exact ⟨lam, h0, h1, hint⟩

/-! ### `disc_central_two`: the point after two inverse central steps -/

namespace DiscCentral

/-- No parameters. State: the point `u`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℂ) (fun _ => ℂ)

/-- The point `2 / (1 + 2 / (1 + u))` after two inverse central steps. -/
def actual : Realization family :=
  realize family (fun _ _ u => 2 / (1 + 2 / (1 + u))) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 10) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {u w : ℂ}, ‖w‖ ≤ 1 → w ≠ 1 → ‖u * (1 - w) - 2‖ ≤ 2 →
    1 + u ≠ 0 ∧ 1 + 2 / (1 + u) ≠ 0 ∧ ‖R.readout () () u * (1 - w) - 2‖ < 2

/-- With the constant point `10`, the start `u = 0` at `w = 0` would give `‖10 - 2‖ < 2`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := (h (u := 0) (w := 0) (by simp) zero_ne_one (by norm_num)).2.2
  norm_num [rejected, realize] at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (2 : ℂ) / (1 + 2 / (1 + 0)) ≠ 2 / (1 + 2 / (1 + 1))
  norm_num

def source : Registration arena (type_of% @disc_central_two) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @disc_central_two,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@disc_central_two) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks.disc_central_two.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks.DiscCentral.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "fn", "arg", "arg", "fn",
        "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DiscCentral

/-! ### `back_ne_of_evenWord`: the backward reading at a point of the disc -/

namespace EvenRead

/-- Parameters: the word `l` and the start `ρ`. State: the point `w`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : List Bool, ℝ) (fun _ => ℂ) (fun _ => ℂ)

/-- The backward reading `back w ρ l`. -/
def actual : Realization family :=
  realize family (fun _ p w => back w (p.2 : ℂ) p.1) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 4) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {l : List Bool}, EvenWord l → ∀ {ρ θ : ℝ}, 0 ≤ ρ → ρ ≤ 2 → 1 < θ →
    2 < back θ ρ l → ∀ {w : ℂ}, ‖w‖ ≤ 1 → R.readout () ⟨l, ρ⟩ w ≠ ((back θ ρ l : ℝ) : ℂ)

/-- With the constant reading `4`, the word `[true]` with `ρ = 1`, `θ = 2` reads `4` at `θ`, and
the law would give `4 ≠ 4`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb : back (2 : ℝ) 1 [true] = 4 := by norm_num [back]
  have := h (l := [true]) (EvenWord.corner EvenWord.nil) (ρ := 1) (θ := 2) (by norm_num)
    (by norm_num) (by norm_num) (by rw [hb]; norm_num) (w := 0) (by simp)
  apply this
  rw [hb]
  simp [rejected, realize]

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨[true], 1⟩, 0, 1, ?_⟩
  change back (0 : ℂ) ((1 : ℝ) : ℂ) [true] ≠ back (1 : ℂ) ((1 : ℝ) : ℂ) [true]
  norm_num [back]

def source : Registration arena (type_of% @back_ne_of_evenWord) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @back_ne_of_evenWord,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@back_ne_of_evenWord) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks.back_ne_of_evenWord.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks.EvenRead.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EvenRead

/-! ### `evenWord_not_rational`: the backward reading at `1 / lam` -/

namespace EvenRational

/-- Parameters: the multiplier `lam` and the rational start `ρ`. State: the word `l`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, ℚ) (fun _ => List Bool) (fun _ => ℝ)

/-- The backward reading `back (1 / lam) ρ l`. -/
def actual : Realization family :=
  realize family (fun _ p l => back (1 / p.1) (p.2 : ℝ) l) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 3) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ}, IsIntegral ℤ lam → 0 < lam → lam < 1 → ∀ {l : List Bool}, EvenWord l →
    ∀ {r ρ : ℚ}, 0 ≤ ρ → ρ ≤ 2 → 2 < r → R.readout () ⟨lam, ρ⟩ l ≠ (r : ℝ)

/-- With the constant reading `3`, the empty word with `ρ = 0` and `r = 3` would give `3 ≠ 3`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨lam, h0, h1, hint⟩ := exists_integral_unit_interval
  exact h hint h0 h1 (l := []) EvenWord.nil (r := 3) (ρ := 0) le_rfl (by norm_num)
    (by norm_num) (by simp [rejected, realize])

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨1, 0⟩, [], [true], ?_⟩
  change back (1 / (1 : ℝ)) ((0 : ℚ) : ℝ) [] ≠ back (1 / (1 : ℝ)) ((0 : ℚ) : ℝ) [true]
  norm_num [back]

def source : Registration arena (type_of% @evenWord_not_rational) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @evenWord_not_rational,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@evenWord_not_rational) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks.evenWord_not_rational.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks.EvenRational.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks
    definition := none
    coordinates := #[0, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EvenRational

/-! ### `odd_central_block`: the reading `mirrorStep lam` in the address hypothesis -/

namespace OddBlock

/-- No parameters. State: the multiplier `lam`. Observation: the reading `mirrorStep lam` in the
clause `= 1` of the hypothesis on the address. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

/-- The reading `mirrorStep lam` as a function of the multiplier. -/
def actual : Realization family :=
  realize family (fun _ _ lam => mirrorStep lam) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => fun _ : ℝ => (1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ}, IsIntegral ℤ lam → lam < 1 → ∀ (q : ℚ) (n : ℕ),
    ((R.readout () () lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) →
    ¬ (q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2) →
    ∃ a c : ℕ, a < c ∧ c < n ∧ Even (c - a) ∧ 2 < (mirrorStep lam)^[a] (q : ℝ) ∧
      2 < (mirrorStep lam)^[c] (q : ℝ) ∧ ∀ i, a < i → i < c → (mirrorStep lam)^[i] (q : ℝ) ≤ 2

/-- With the constant reading `1`, the start `10` at `lam = 0` reaches `1` after one step, the
start avoids the exceptions, and no pair `a < c < 1` exists. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hq : ¬ ((10 : ℚ) = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * ((10 : ℚ) - 1) = 10 + 2) := by
    rintro (h10 | ⟨k, hk⟩)
    · norm_num at h10
    · have hk' : (-2 : ℚ) ^ k = 1 / 3 := by linarith
      have habs : (1 : ℚ) ≤ |(-2 : ℚ) ^ k| := by
        rw [abs_pow]; exact one_le_pow₀ (by norm_num)
      rw [hk'] at habs
      norm_num at habs
  obtain ⟨a, c, hac, hc, -⟩ := h (lam := 0) isIntegral_zero zero_lt_one 10 1
    (Or.inl (by simp [rejected, realize])) hq
  omega

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  change mirrorStep 0 = mirrorStep 1 at h
  have := congrFun h 3
  norm_num [mirrorStep] at this

def source : Registration arena (type_of% @odd_central_block) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @odd_central_block,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@odd_central_block) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks.odd_central_block.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks.OddBlock.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "fn", "arg", "fn", "arg", "fn",
        "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OddBlock

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks
