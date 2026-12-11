import D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks
import D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-! Source-realized audits of the even-blocks module. Each registration reads one quantity of the
statement: the point reached after two inverse central steps, the backward reading of a word at a
point of the closed unit disc, the backward reading of a word at the multiplier `1 / lam` as a
function of the start, and the point of the orbit at the step `n` where it returns to a
rational. -/

set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField

/-- A multiplier in `(0, 1)` with a conjugate of modulus at least `1`: an algebraic integer from
the integer family, with the embedding given by Kronecker's theorem. -/
private theorem exists_unit_interval_conj :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∃ σ : ℚ⟮lam⟯ →+* ℂ, 1 ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖ := by
  obtain ⟨lam, h0, h1, hint, -⟩ :=
    _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.integer_family_main
      1 1 1 le_rfl le_rfl le_rfl 4 (by decide) (by norm_num) (by omega)
  refine ⟨lam, h0, h1, ?_⟩
  set g := AdjoinSimple.gen ℚ lam
  have hQ : IsIntegral ℚ lam := hint.tower_top
  have : FiniteDimensional ℚ ℚ⟮lam⟯ := adjoin.finiteDimensional hQ
  have : NumberField ℚ⟮lam⟯ := ⟨⟩
  have hgi : IsIntegral ℤ g := by
    rw [← isIntegral_algebraMap_iff (A := ℚ⟮lam⟯) (B := ℝ)]
    rw [AdjoinSimple.algebraMap_gen]; exact hint
  have hg0 : g ≠ 0 := by
    intro hg
    have := AdjoinSimple.algebraMap_gen ℚ lam
    rw [show AdjoinSimple.gen ℚ lam = g from rfl, hg, map_zero] at this
    exact h0.ne' this.symm
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk, hgk⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one
    (K := ℚ⟮lam⟯) (A := ℂ) hg0 hgi (fun φ => (hcon φ).le)
  have := congrArg (algebraMap ℚ⟮lam⟯ ℝ) hgk
  rw [map_pow, AdjoinSimple.algebraMap_gen, map_one] at this
  have h1' : lam ^ k < 1 := pow_lt_one₀ h0.le h1 hk.ne'
  linarith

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

/-! ### `back_le_of_evenWord`: the backward reading at a point of the disc -/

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
  Law R := ∀ {l : List Bool}, EvenWord l → ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ 2 → ∀ {w : ℂ}, ‖w‖ ≤ 1 →
    ∀ {t : ℝ}, R.readout () ⟨l, ρ⟩ w = (t : ℂ) → t ≤ back 1 ρ l

/-- With the constant reading `4`, the word `[true]` with `ρ = 1` at `w = 0` would give
`4 ≤ back 1 1 [true] = 3`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := h (l := [true]) (EvenWord.corner EvenWord.nil) (ρ := 1) (by norm_num) (by norm_num)
    (w := 0) (by simp) (t := 4) (by simp [rejected, realize])
  norm_num [back] at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨[true], 1⟩, 0, 1, ?_⟩
  change back (0 : ℂ) ((1 : ℝ) : ℂ) [true] ≠ back (1 : ℂ) ((1 : ℝ) : ℂ) [true]
  norm_num [back]

def source : Registration arena (type_of% @back_le_of_evenWord) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @back_le_of_evenWord,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@back_le_of_evenWord) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks.back_le_of_evenWord.__information_unit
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
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "domain",
        "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EvenRead

/-! ### `evenWord_not_rational`: the backward reading at `1 / lam` -/

namespace EvenRational

/-- Parameters: the multiplier `lam` and the word `l`. State: the rational start `ρ`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, List Bool) (fun _ => ℚ) (fun _ => ℝ)

/-- The backward reading `back (1 / lam) ρ l`. -/
def actual : Realization family :=
  realize family (fun _ p ρ => back (1 / p.1) (ρ : ℝ) p.2) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 3) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ), 1 ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖ →
    ∀ {l : List Bool}, EvenWord l → ∀ {r ρ : ℚ}, 0 ≤ ρ → ρ ≤ 2 → back 1 (ρ : ℝ) l < r →
    R.readout () ⟨lam, l⟩ ρ ≠ (r : ℝ)

/-- With the constant reading `3`, the word `[true]` with `ρ = 0`, whose reading at `1` is `2`,
and `r = 3` would give `3 ≠ 3`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨lam, -, -, σ, hσ⟩ := exists_unit_interval_conj
  exact h σ hσ (l := [true]) (EvenWord.corner EvenWord.nil) (r := 3) (ρ := 0) le_rfl (by norm_num)
    (by norm_num [back]) (by simp [rejected, realize])

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨1 / 2, [true]⟩, 0, 1, ?_⟩
  change back (1 / (1 / 2 : ℝ)) ((0 : ℚ) : ℝ) [true] ≠ back (1 / (1 / 2 : ℝ)) ((1 : ℚ) : ℝ) [true]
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
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EvenRational

/-! ### `odd_central_block`: the point of the orbit at the return step -/

namespace OddBlock

/-- Parameters: the multiplier `lam` and the rational start `q`. State: the number of steps `n`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, ℚ) (fun _ => ℕ) (fun _ => ℝ)

/-- The point `(mirrorStep lam)^[n] q` of the orbit. -/
def actual : Realization family :=
  realize family (fun _ p n => (mirrorStep p.1)^[n] (p.2 : ℝ)) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ), 1 ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖ → 0 < lam → lam < 1 →
    ∀ (q : ℚ) (n : ℕ) {ρn : ℚ}, R.readout () ⟨lam, q⟩ n = (ρn : ℝ) → ρn ≤ 2 →
    (∃ a, a < n ∧ 2 < (mirrorStep lam)^[a] (q : ℝ)) →
    ∃ a c : ℕ, a < c ∧ c < n ∧ Even (c - a) ∧ 2 < (mirrorStep lam)^[a] (q : ℝ) ∧
      2 < (mirrorStep lam)^[c] (q : ℝ) ∧ ∀ i, a < i → i < c → (mirrorStep lam)^[i] (q : ℝ) ≤ 2

/-- With the constant point `0`, the start `3` with `n = 1` and `ρn = 0` takes a corner step at
step `0`, and no pair `a < c < 1` exists. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨lam, h0, h1, σ, hσ⟩ := exists_unit_interval_conj
  obtain ⟨a, c, hac, hc, -⟩ := h σ hσ h0 h1 3 1 (ρn := 0) (by simp [rejected, realize])
    (by norm_num) ⟨0, zero_lt_one, by norm_num⟩
  omega

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨0, 3⟩, 0, 1, ?_⟩
  change (mirrorStep 0)^[0] ((3 : ℚ) : ℝ) ≠ (mirrorStep 0)^[1] ((3 : ℚ) : ℝ)
  norm_num [mirrorStep]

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
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "domain",
        "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OddBlock

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks
