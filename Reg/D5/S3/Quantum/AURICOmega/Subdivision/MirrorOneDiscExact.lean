import D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscExact
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.Mechanism

/-! Source-realized audits of the exact one-disc module. The nesting lemma reads the weight
`μ 0` of the first image in the clause that admits the instance `k = m`; the classification reads
the real part of `τ` in the half-plane condition; the hitting criterion reads the rational start
`q` as it enters the mirror-line orbit. The half-plane condition is witnessed by
`τ = 3/10 + (4/5) i`, which satisfies both inequalities and fails the one-disc condition at
`k = 4`; the hitting criterion is witnessed by the multiplier `-2`. -/

set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscExact
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscExact
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc (rhs_ten)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField Polynomial Metric

/-! ### The point `3/10 + (4/5) i` -/

/-- The point `3/10 + (4/5) i` of the right half-plane. -/
private def tauW : ℂ := (3 / 10 : ℂ) + (4 / 5 : ℂ) * Complex.I

private theorem tauW_re : tauW.re = 3 / 10 := by simp [tauW]

private theorem tauW_im : tauW.im = 4 / 5 := by simp [tauW]

private theorem tauW_sq_norm : ‖tauW‖ ^ 2 = 73 / 100 := by
  rw [Complex.sq_norm, Complex.normSq_apply, tauW_re, tauW_im]; norm_num

/-- Both inequalities hold at `3/10 + (4/5) i`. -/
private theorem tauW_ineq : tauW.im ^ 2 < 1 + tauW.re ∧
    ‖tauW‖ ^ 3 + (2 + 3 * tauW.re) * ‖tauW‖ ^ 2 < (1 + tauW.re) * (2 + 4 * tauW.re ^ 2) := by
  have hρ0 := norm_nonneg tauW
  have hρ : ‖tauW‖ < 43 / 50 := by nlinarith [tauW_sq_norm]
  have h3 : ‖tauW‖ ^ 3 = ‖tauW‖ * ‖tauW‖ ^ 2 := by ring
  rw [tauW_re, tauW_im, h3, tauW_sq_norm]
  constructor <;> nlinarith

/-- The one-disc condition fails at `3/10 + (4/5) i`, at the instance `k = 4`. -/
private theorem not_oneDisc_tauW : ¬ OneDisc tauW := by
  intro H
  have h4 := H 4 (by norm_num)
  have e4 : (fun s : ℂ => tauW * s + 2)^[4] 1
      = tauW ^ 4 + 2 * tauW ^ 3 + 2 * tauW ^ 2 + 2 * tauW + 2 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id]; ring
  rw [e4] at h4
  have e : ‖tauW‖ ^ 4 = (‖tauW‖ ^ 2) ^ 2 := by ring
  rw [e, tauW_sq_norm] at h4
  simp [tauW, pow_succ] at h4
  norm_num at h4

/-! ### `oneDisc_iff_of_nest`: the weight of the first image -/

namespace Nest

/-- No parameter. State: the weights. Observation: the weight of the first image. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ → ℝ) (fun _ => ℝ)

/-- The weight `μ 0`. -/
def actual : Realization family :=
  realize family (fun _ _ μ => μ 0) (fun e => nomatch e)

/-- The weight `μ 0 - 1`. For `m ≥ 1` the weights sum to `μ 0` plus the nonnegative weights
`μ j`, `1 ≤ j`, so they never sum to `μ 0 - 1`: this reading removes the instance `k = m` from the
right side. -/
private def rejected : Realization family :=
  realize family (fun _ _ μ => μ 0 - 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (τ : ℂ) {m : ℕ} (μ : ℕ → ℝ),
    (∀ j < m, 1 ≤ j → 0 ≤ μ j) →
    ∑ j ∈ Finset.range m, μ j - μ 0 ≤ 1 →
    ∑ j ∈ Finset.range m, μ j ≤ 1 →
    ‖(fun s : ℂ => τ * s + 2)^[m] 1
          - ∑ j ∈ Finset.range m, (μ j : ℂ) * (fun s : ℂ => τ * s + 2)^[j] 1‖ + ‖τ‖ ^ m
        ≤ ∑ j ∈ Finset.range m, μ j * ‖τ‖ ^ j →
    (OneDisc τ ↔ ∀ k : ℕ, 1 ≤ k →
      (k < m ∨ (k = m ∧ ∑ j ∈ Finset.range m, μ j = R.readout () () μ)) →
      ‖τ‖ ^ k < ((fun s : ℂ => τ * s + 2)^[k] 1).re)

/-- With the reading `μ 0 - 1`, `τ = -1`, `m = 1` and the weight `1`: the nesting condition reads
`‖1 - 1‖ + 1 ≤ 1`, the right side is vacuous, and the one-disc condition fails at `-1`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have H := (h ((-(1 : ℝ) : ℝ) : ℂ) (m := 1) (fun _ => 1) (fun _ _ _ => zero_le_one) (by simp)
    (by simp) (by simp; norm_num)).2 fun k hk hk' => ?_
  · exact lt_irrefl _ ((oneDisc_neg_real_iff 1).1 H)
  · rcases hk' with hk1 | ⟨_, h0⟩
    · omega
    · simp [rejected, realize] at h0

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), fun _ => (0 : ℝ), fun _ => (1 : ℝ), ?_⟩
  change (0 : ℝ) ≠ 1
  norm_num

def source : Registration arena (type_of% @oneDisc_iff_of_nest) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @oneDisc_iff_of_nest,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@oneDisc_iff_of_nest) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscExact.oneDisc_iff_of_nest.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscExact.Nest.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscExact
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "body",
        "domain", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Nest

/-! ### `oneDisc_iff_of_re_nonpos`: the real part in the half-plane condition -/

namespace Classification

/-- No parameter. State: the point `τ`. Observation: its real part. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

/-- The real part `τ.re`. -/
def actual : Realization family :=
  realize family (fun _ _ τ => τ.re) (fun e => nomatch e)

/-- The constant `0`, which drops the half-plane condition from the second half. -/
private def rejected : Realization family :=
  realize family (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (τ : ℂ),
    (OneDisc τ → τ.im ^ 2 < 1 + τ.re ∧
      ‖τ‖ ^ 3 + (2 + 3 * τ.re) * ‖τ‖ ^ 2 < (1 + τ.re) * (2 + 4 * τ.re ^ 2)) ∧
    (R.readout () () τ ≤ 0 → τ.im ^ 2 < 1 + τ.re ∧
      ‖τ‖ ^ 3 + (2 + 3 * τ.re) * ‖τ‖ ^ 2 < (1 + τ.re) * (2 + 4 * τ.re ^ 2) → OneDisc τ)

/-- With the constant `0` at `τ = 3/10 + (4/5) i`: both inequalities hold, and the one-disc
condition fails at `k = 4`. -/
theorem rejected_law : ¬ arena.Law rejected :=
  fun h => not_oneDisc_tauW ((h tauW).2 (by simp [rejected, realize]) tauW_ineq)

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), (0 : ℂ), (1 : ℂ), ?_⟩
  change (0 : ℂ).re ≠ (1 : ℂ).re
  norm_num

def source : Registration arena (type_of% @oneDisc_iff_of_re_nonpos) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @oneDisc_iff_of_re_nonpos,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@oneDisc_iff_of_re_nonpos) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscExact.oneDisc_iff_of_re_nonpos.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscExact.Classification.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscExact
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Classification

/-! ### `mirrorStep_hits_iff_of_re_nonpos`: the rational start -/

namespace Hits

abbrev arena : Arena where
  signature := MirrorConjugateDisc.Ray.family
  Law R := ∀ {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ),
    (σ (AdjoinSimple.gen ℚ lam)).re ≤ 0 →
    (σ (AdjoinSimple.gen ℚ lam)).im ^ 2
        < ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 4
          + (σ (AdjoinSimple.gen ℚ lam)).re * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 →
    ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 3 + 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 4
          + 3 * (σ (AdjoinSimple.gen ℚ lam)).re * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2
        < 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 6
          + 2 * (σ (AdjoinSimple.gen ℚ lam)).re * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 4
          + 4 * (σ (AdjoinSimple.gen ℚ lam)).re ^ 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2
          + 4 * (σ (AdjoinSimple.gen ℚ lam)).re ^ 3 → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (R.readout () () q) = 1 ∨
      (mirrorStep lam)^[n] (q : ℝ) = 2) ↔ q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

/-- With the constant start `1`, the multiplier `-2` and the real embedding: `y = -2` passes
`-2 ≤ 0`, `0 < 16 - 8` and `8 + 32 - 24 < 128 - 64 + 64 - 32`, and the rejected law would put
`10` on the trivial list. -/
theorem rejected_law : ¬ arena.Law MirrorConjugateDisc.Ray.rejected := by
  intro h
  let σ : ℚ⟮(-2 : ℝ)⟯ →+* ℂ := Complex.ofRealHom.comp (algebraMap ℚ⟮(-2 : ℝ)⟯ ℝ)
  have hg : σ (AdjoinSimple.gen ℚ (-2 : ℝ)) = ((-2 : ℝ) : ℂ) := by
    simp only [σ, RingHom.comp_apply, AdjoinSimple.algebraMap_gen, Complex.ofRealHom_eq_coe]
  have hn : ‖((-2 : ℝ) : ℂ)‖ = 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; norm_num
  refine rhs_ten ((h (lam := -2) σ ?_ ?_ ?_ 10).1
    ⟨0, Or.inl (by simp [MirrorConjugateDisc.Ray.rejected, realize])⟩)
  · rw [hg, Complex.ofReal_re]; norm_num
  · rw [hg, hn, Complex.ofReal_re, Complex.ofReal_im]; norm_num
  · rw [hg, hn, Complex.ofReal_re]; norm_num

def source : Registration arena (type_of% @mirrorStep_hits_iff_of_re_nonpos) where
  actual := MirrorConjugateDisc.Ray.actual
  bridge := by simp only [MirrorConjugateDisc.Ray.actual, realize]
  variation := ⟨by simpa only [arena, MirrorConjugateDisc.Ray.actual, realize] using
      @mirrorStep_hits_iff_of_re_nonpos,
    MirrorConjugateDisc.Ray.rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law
    MirrorConjugateDisc.Ray.actual MirrorConjugateDisc.Ray.rejected rejected_law
  dependence := MirrorConjugateDisc.Ray.dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_re_nonpos) (Realization MirrorConjugateDisc.Ray.family) Unit Unit
    where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscExact.mirrorStep_hits_iff_of_re_nonpos.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscExact.Hits.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize MirrorConjugateDisc.Ray.family MirrorConjugateDisc.Ray.actual.readout
    MirrorConjugateDisc.Ray.actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscExact
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body",
        "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Hits

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscExact

end
