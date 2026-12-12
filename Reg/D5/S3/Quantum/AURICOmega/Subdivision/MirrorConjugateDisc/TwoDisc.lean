import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.Common

/-! Source-realized audits of the two-disc statements of the mirror conjugate disc module: the
two-disc union as a function of the radius `r`, the norm of a point of that union, the bound that
a rational start must exceed, and the multiplier `ρ * exp (-φ * I)` of the explicit two-disc
condition. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField Complex Metric Polynomial
open scoped Real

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
  Law R := ∀ (ρ φ : ℝ), 0 < ρ →
    ((⌊π / (3 * φ)⌋₊ : ℝ) + 1) * ρ ^ ⌊π / (3 * φ)⌋₊ ≥ 7 →
    ‖2 / (1 - (ρ : ℂ) * exp (-(φ : ℂ) * I))‖ * (1 - ρ ^ (π / (2 * φ))) ≥ 9 →
    TwoDisc (R.readout () ρ φ) (1 / 2) (1 / 2)

theorem rejected_law : ¬ arena.Law rejected :=
  fun h => not_twoDisc_neg_two (h (19 / 20) (π / 60) (by norm_num) near_N1 near_N2)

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
      path := #["body", "body", "body", "body", "body", "fn", "fn", "arg"]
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
    0 < ρ →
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
  have := h (inclC 1) (19 / 20) (π / 60) (Or.inl rfl) (by norm_num) near_N1 near_N2
    hq 49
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

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
