import D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks
import D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress

/-! Source-realized audits of the corner-blocks module. Each registration reads one quantity of
the statement: the modulus of a root of a polynomial with one sign change and the root itself in
the equality case, the image of `lam` under an embedding after a corner relation, the end point of
the corner relation and of a run of corner steps, the value of the key polynomial at the
multiplier in the key relation, and the point reached after a corner step, a central step and a
run of corner steps. -/

set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField Finset Polynomial

/-- The image of `√2` in `ℚ⟮√2⟯` squares to `2`. -/
private theorem gen_sqrt_two_sq : AdjoinSimple.gen ℚ (√2 : ℝ) ^ 2 = 2 := by
  apply (algebraMap ℚ⟮(√2 : ℝ)⟯ ℝ).injective
  rw [map_pow, AdjoinSimple.algebraMap_gen, map_ofNat, Real.sq_sqrt (by norm_num)]

/-- `√2` is an algebraic integer. -/
private theorem isIntegral_sqrt_two : IsIntegral ℤ (√2 : ℝ) :=
  ⟨X ^ 2 - C 2, monic_X_pow_sub_C 2 (by norm_num),
    by simp [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]⟩

/-- The multiplier `√2` has no real conjugate `σ` with `1 ≤ √2 σ(√2)` dominating the others: its
conjugate `-√2` has the same modulus. -/
private theorem not_conj_sqrt_two :
    ¬ ∃ σ : ℚ⟮(√2 : ℝ)⟯ →+* ℝ, 1 ≤ √2 * σ (AdjoinSimple.gen ℚ (√2 : ℝ)) ∧
      ∀ τ : ℚ⟮(√2 : ℝ)⟯ →+* ℂ,
        τ (AdjoinSimple.gen ℚ (√2 : ℝ)) = ((σ (AdjoinSimple.gen ℚ (√2 : ℝ)) : ℝ) : ℂ) ∨
        τ (AdjoinSimple.gen ℚ (√2 : ℝ)) = ((√2 : ℝ) : ℂ) ∨
        ‖τ (AdjoinSimple.gen ℚ (√2 : ℝ))‖ < √2 := by
  rintro ⟨σ, h1, hτ⟩
  obtain ⟨σ0, hσ0⟩ :=
    Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress.exists_conj_sqrt_two
  have hs2 : σ0 (AdjoinSimple.gen ℚ (√2 : ℝ)) ^ 2 = 2 := by
    rw [← map_pow, gen_sqrt_two_sq, map_ofNat]
  have hsq : (0 : ℝ) < √2 := by positivity
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rcases hτ ((algebraMap ℝ ℂ).comp σ0) with h | h | h <;>
    simp only [RingHom.coe_comp, Function.comp_apply, Complex.coe_algebraMap] at h
  · have h' := Complex.ofReal_injective h
    rw [← h'] at h1
    nlinarith
  · have h' := Complex.ofReal_injective h
    linarith
  · rw [Complex.norm_real, Real.norm_eq_abs] at h
    have habs : |σ0 (AdjoinSimple.gen ℚ (√2 : ℝ))| ^ 2 = 2 := by rw [sq_abs]; exact hs2
    nlinarith [abs_nonneg (σ0 (AdjoinSimple.gen ℚ (√2 : ℝ)))]

/-- An algebraic integer in `(0, 1)`, from the integer family. -/
private theorem exists_integral_unit_interval :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ IsIntegral ℤ lam := by
  obtain ⟨lam, h0, h1, hint, -⟩ :=
    _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.integer_family_main
      1 1 1 le_rfl le_rfl le_rfl 4 (by decide) (by norm_num) (by omega)
  exact ⟨lam, h0, h1, hint⟩

/-! ### `norm_le_of_dominant_root`: the modulus of the root -/

namespace DominantRoot

/-- Parameter: the positive root `t`. State: the complex root `z`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ℝ (fun _ => ℂ) (fun _ => ℝ)

/-- The modulus of `z`. -/
def actual : Realization family :=
  realize family (fun _ _ z => ‖z‖) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {c t : ℝ} {a : ℕ → ℝ} {n : ℕ} {z : ℂ}, c ≠ 0 → (∀ i < n, 0 ≤ a i) → 0 < t →
    c * t ^ n = ∑ i ∈ range n, a i * t ^ i →
    (c : ℂ) * z ^ n = ∑ i ∈ range n, (a i : ℂ) * z ^ i → R.readout () t z ≤ t

/-- With the constant modulus `2`, the relation `z = 1` at `t = 1` would give `2 ≤ 1`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := h (c := 1) (t := 1) (a := fun _ => 1) (n := 1) (z := 1) one_ne_zero
    (fun _ _ => zero_le_one) one_pos (by simp) (by simp)
  simp [rejected, realize] at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  change ‖(0 : ℂ)‖ ≠ ‖(1 : ℂ)‖
  simp

def source : Registration arena (type_of% @norm_le_of_dominant_root) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @norm_le_of_dominant_root,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@norm_le_of_dominant_root) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks.norm_le_of_dominant_root.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks.DominantRoot.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DominantRoot

/-! ### `eq_of_dominant_root_of_norm_eq`: the root in the equality case -/

namespace DominantEq

/-- Parameter: the positive root `t`. State: the complex root `z`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ℝ (fun _ => ℂ) (fun _ => ℂ)

/-- The root `z` itself. -/
def actual : Realization family :=
  realize family (fun _ _ z => z) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {c t : ℝ} {a : ℕ → ℝ} {n : ℕ} {z : ℂ}, (∀ i < n, 0 ≤ a i) → 0 < t →
    c * t ^ n = ∑ i ∈ range n, a i * t ^ i →
    (c : ℂ) * z ^ n = ∑ i ∈ range n, (a i : ℂ) * z ^ i →
    1 ≤ n → 0 < a (n - 1) → ‖z‖ = t → R.readout () t z = (t : ℂ)

/-- With the constant root `0`, the relation `z = 1` at `t = 1` would give `0 = 1`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := h (c := 1) (t := 1) (a := fun _ => 1) (n := 1) (z := 1)
    (fun _ _ => zero_le_one) one_pos (by simp) (by simp) le_rfl one_pos (by simp)
  simp [rejected, realize] at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  change (0 : ℂ) ≠ 1
  simp

def source : Registration arena (type_of% @eq_of_dominant_root_of_norm_eq) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @eq_of_dominant_root_of_norm_eq,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eq_of_dominant_root_of_norm_eq) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks.eq_of_dominant_root_of_norm_eq.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks.DominantEq.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DominantEq

/-! ### `corner_relation_conj`: the image of `lam` -/

namespace CornerConj

/-- Parameter: the multiplier `lam`. State: an embedding `τ` of `ℚ⟮lam⟯` into `ℂ`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ℝ (fun lam => ℚ⟮lam⟯ →+* ℂ) (fun _ => ℂ)

/-- The image of `lam` under `τ`. -/
def actual : Realization family :=
  realize family (fun _ lam τ => τ (AdjoinSimple.gen ℚ lam)) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ}, 0 < lam → ∀ {j : ℕ}, 1 ≤ j → ∀ {r ρ : ℚ}, 0 ≤ ρ → r ≠ 2 →
    lam ^ j * (r : ℝ) - 2 * ∑ i ∈ range j, lam ^ (i + 1) = (ρ : ℝ) →
    ∀ (τ : ℚ⟮lam⟯ →+* ℂ),
    R.readout () lam τ = (lam : ℂ) ∨ ‖τ (AdjoinSimple.gen ℚ lam)‖ < lam

/-- With the constant image `0`, the corner relation `3 ↦ 1` at `lam = 1` and the inclusion would
give `0 = 1` or `1 < 1`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := h (lam := 1) one_pos (j := 1) le_rfl (r := 3) (ρ := 1) zero_le_one (by norm_num)
    (by norm_num) ((algebraMap ℝ ℂ).comp (algebraMap ℚ⟮(1 : ℝ)⟯ ℝ))
  simp [rejected, realize] at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  obtain ⟨σ0, hσ0⟩ :=
    Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress.exists_conj_sqrt_two
  refine ⟨√2, (algebraMap ℝ ℂ).comp (algebraMap ℚ⟮(√2 : ℝ)⟯ ℝ), (algebraMap ℝ ℂ).comp σ0, ?_⟩
  change ((algebraMap ℝ ℂ).comp (algebraMap ℚ⟮(√2 : ℝ)⟯ ℝ)) (AdjoinSimple.gen ℚ (√2 : ℝ)) ≠
    ((algebraMap ℝ ℂ).comp σ0) (AdjoinSimple.gen ℚ (√2 : ℝ))
  simp only [RingHom.coe_comp, Function.comp_apply, AdjoinSimple.algebraMap_gen,
    Complex.coe_algebraMap]
  intro h
  have h' := Complex.ofReal_injective h
  have : (0 : ℝ) < √2 := by positivity
  linarith

def source : Registration arena (type_of% @corner_relation_conj) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @corner_relation_conj,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@corner_relation_conj) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks.corner_relation_conj.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks.CornerConj.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CornerConj

/-! ### `corner_relation_iff`: the end point of the corner relation -/

namespace CornerIff

/-- Parameters: the multiplier `lam` and the number of steps `j`. State: the rational start `r`.
-/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, ℕ) (fun _ => ℚ) (fun _ => ℝ)

/-- The end point `lam ^ j r - 2 ∑ i < j, lam ^ (i + 1)`. -/
def actual : Realization family :=
  realize family (fun _ p r => p.1 ^ p.2 * (r : ℝ) - 2 * ∑ i ∈ range p.2, p.1 ^ (i + 1))
    (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ}, IsIntegral ℤ lam → 0 < lam → lam < 1 → ∀ (j : ℕ) (r ρ : ℚ), 0 ≤ ρ →
    (R.readout () ⟨lam, j⟩ r = (ρ : ℝ) ↔ (j = 0 ∧ r = ρ) ∨ (j = 1 ∧ ρ = 0 ∧ r = 2))

/-- With the constant end point `0`, the case `j = 0`, `r = 1`, `ρ = 0` would give `1 = 0`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨lam, h0, h1, hint⟩ := exists_integral_unit_interval
  have := (h hint h0 h1 0 1 0 le_rfl).1 (by simp [rejected, realize])
  norm_num at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨1, 1⟩, 0, 1, ?_⟩
  change (1 : ℝ) ^ 1 * ((0 : ℚ) : ℝ) - 2 * ∑ i ∈ range 1, (1 : ℝ) ^ (i + 1) ≠
    (1 : ℝ) ^ 1 * ((1 : ℚ) : ℝ) - 2 * ∑ i ∈ range 1, (1 : ℝ) ^ (i + 1)
  norm_num

def source : Registration arena (type_of% @corner_relation_iff) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @corner_relation_iff,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@corner_relation_iff) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks.corner_relation_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks.CornerIff.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CornerIff

/-! ### `corner_run_irrational`: the end point of a run of corner steps -/

namespace CornerRun

/-- Parameters: the multiplier `lam` and the rational start `r`. State: the number of steps `j`.
-/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, ℚ) (fun _ => ℕ) (fun _ => ℝ)

/-- The point reached from `r` after `j` steps of `mirrorStep lam`. -/
def actual : Realization family :=
  realize family (fun _ p j => (mirrorStep p.1)^[j] (p.2 : ℝ)) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ}, IsIntegral ℤ lam → 0 < lam → lam < 1 → ∀ (r : ℚ) {j : ℕ}, 1 ≤ j →
    (∀ i < j, 2 < (mirrorStep lam)^[i] (r : ℝ)) → Irrational (R.readout () ⟨lam, r⟩ j)

/-- With the constant end point `0`, one corner step from `3` would make `0` irrational. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨lam, h0, h1, hint⟩ := exists_integral_unit_interval
  have := h hint h0 h1 3 (j := 1) le_rfl (fun i hi => by
    obtain rfl : i = 0 := by omega
    norm_num)
  exact this ⟨0, by simp [rejected, realize]⟩

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨0, 3⟩, 0, 1, ?_⟩
  change (mirrorStep 0)^[0] ((3 : ℚ) : ℝ) ≠ (mirrorStep 0)^[1] ((3 : ℚ) : ℝ)
  norm_num [mirrorStep]

def source : Registration arena (type_of% @corner_run_irrational) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @corner_run_irrational,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@corner_run_irrational) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks.corner_run_irrational.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks.CornerRun.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CornerRun

/-! ### `key_relation_roots`: the key polynomial at the multiplier -/

namespace KeyRoots

/-- Parameters: the multiplier `lam` and the real coefficients `x`, `ρ`. State: the index `j`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, Σ _ : ℝ, ℝ) (fun _ => ℕ) (fun _ => ℝ)

/-- The value `x (ρ + 2 ∑ i < j, lam ^ (i + 1) + 3 lam ^ (j + 1))`. -/
def actual : Realization family :=
  realize family (fun _ p j => p.2.1 * (p.2.2 + 2 * ∑ i ∈ range j, p.1 ^ (i + 1) +
    3 * p.1 ^ (j + 1))) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ p j => 2 * p.1 ^ j) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam x ρ : ℝ}, 0 < lam → 0 ≤ ρ → ∀ (j : ℕ),
    R.readout () ⟨lam, x, ρ⟩ j = 2 * lam ^ j →
    ∃ β : ℝ, lam ≤ β ∧
      x * (ρ + 2 * ∑ i ∈ range j, β ^ (i + 1) + 3 * β ^ (j + 1)) = 2 * β ^ j ∧
      ∀ z : ℂ, (x : ℂ) * ((ρ : ℂ) + 2 * ∑ i ∈ range j, z ^ (i + 1) + 3 * z ^ (j + 1)) = 2 * z ^ j →
        z = (β : ℂ) ∨ z = (lam : ℂ) ∨ ‖z‖ < lam

/-- With the value `2 lam ^ j` in place of the key polynomial, `lam = 1`, `x = ρ = 0` and `j = 0`
would give a root `β` of `0 = 2`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨β, -, hβ, -⟩ := h (lam := 1) (x := 0) (ρ := 0) one_pos le_rfl 0
    (by simp [rejected, realize])
  norm_num at hβ

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨1, 1, 0⟩, 0, 1, ?_⟩
  change (1 : ℝ) * (0 + 2 * ∑ i ∈ range 0, (1 : ℝ) ^ (i + 1) + 3 * 1 ^ (0 + 1)) ≠
    1 * (0 + 2 * ∑ i ∈ range 1, (1 : ℝ) ^ (i + 1) + 3 * 1 ^ (1 + 1))
  norm_num

def source : Registration arena (type_of% @key_relation_roots) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @key_relation_roots,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@key_relation_roots) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks.key_relation_roots.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks.KeyRoots.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end KeyRoots

/-! ### `key_relation_conj`: the key polynomial at the multiplier, rational coefficients -/

namespace KeyConj

/-- Parameters: the multiplier `lam` and the rational coefficients `x`, `ρ`. State: the index
`j`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, Σ _ : ℚ, ℚ) (fun _ => ℕ) (fun _ => ℝ)

/-- The value `x (ρ + 2 ∑ i < j, lam ^ (i + 1) + 3 lam ^ (j + 1))`. -/
def actual : Realization family :=
  realize family (fun _ p j => (p.2.1 : ℝ) * ((p.2.2 : ℝ) + 2 * ∑ i ∈ range j, p.1 ^ (i + 1) +
    3 * p.1 ^ (j + 1))) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ p j => 2 * p.1 ^ j) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ}, IsIntegral ℤ lam → 0 < lam → ∀ {x ρ : ℚ}, 0 ≤ ρ → ∀ (j : ℕ),
    R.readout () ⟨lam, x, ρ⟩ j = 2 * lam ^ j →
    ∃ σ : ℚ⟮lam⟯ →+* ℝ, 1 ≤ lam * σ (AdjoinSimple.gen ℚ lam) ∧
      ∀ τ : ℚ⟮lam⟯ →+* ℂ,
        τ (AdjoinSimple.gen ℚ lam) = ((σ (AdjoinSimple.gen ℚ lam) : ℝ) : ℂ) ∨
        τ (AdjoinSimple.gen ℚ lam) = (lam : ℂ) ∨ ‖τ (AdjoinSimple.gen ℚ lam)‖ < lam

/-- With the value `2 lam ^ j` in place of the key polynomial, the hypothesis holds at
`lam = √2`, whose conjugate `-√2` has the same modulus. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact not_conj_sqrt_two (h isIntegral_sqrt_two (by positivity) (x := 0) (ρ := 0) le_rfl 0
    (by simp [rejected, realize]))

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨1, 1, 0⟩, 0, 1, ?_⟩
  change ((1 : ℚ) : ℝ) * (((0 : ℚ) : ℝ) + 2 * ∑ i ∈ range 0, (1 : ℝ) ^ (i + 1) + 3 * 1 ^ (0 + 1)) ≠
    ((1 : ℚ) : ℝ) * (((0 : ℚ) : ℝ) + 2 * ∑ i ∈ range 1, (1 : ℝ) ^ (i + 1) + 3 * 1 ^ (1 + 1))
  norm_num

def source : Registration arena (type_of% @key_relation_conj) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @key_relation_conj,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@key_relation_conj) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks.key_relation_conj.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks.KeyConj.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end KeyConj

/-! ### `corner_central_corner_conj`: the point reached after the address shape -/

namespace Shape

/-- Parameters: the multiplier `lam` and the rational start `r`. State: the length `k` of the last
corner run. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, ℚ) (fun _ => ℕ) (fun _ => ℝ)

/-- The point reached from `r` after `k + 2` steps of `mirrorStep lam`. -/
def actual : Realization family :=
  realize family (fun _ p k => (mirrorStep p.1)^[k + 2] (p.2 : ℝ)) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ}, IsIntegral ℤ lam → 0 < lam → ∀ {r ρ : ℚ} {k : ℕ}, 2 < r →
    lam * ((r : ℝ) - 2) ≤ 2 → (∀ i < k, 2 < (mirrorStep lam)^[i + 2] (r : ℝ)) →
    R.readout () ⟨lam, r⟩ k = (ρ : ℝ) →
    ∃ σ : ℚ⟮lam⟯ →+* ℝ, 1 ≤ lam * σ (AdjoinSimple.gen ℚ lam) ∧
      ∀ τ : ℚ⟮lam⟯ →+* ℂ,
        τ (AdjoinSimple.gen ℚ lam) = ((σ (AdjoinSimple.gen ℚ lam) : ℝ) : ℂ) ∨
        τ (AdjoinSimple.gen ℚ lam) = (lam : ℂ) ∨ ‖τ (AdjoinSimple.gen ℚ lam)‖ < lam

/-- With the constant point `0`, the start `3` at `lam = √2` with `k = 0` and `ρ = 0` would give
the conclusion at `√2`, whose conjugate `-√2` has the same modulus. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq0 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  exact not_conj_sqrt_two (h isIntegral_sqrt_two (by positivity) (r := 3) (ρ := 0) (k := 0)
    (by norm_num) (by push_cast; nlinarith) (fun i hi => absurd hi (Nat.not_lt_zero i))
    (by simp [rejected, realize]))

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨0, 3⟩, 0, 1, ?_⟩
  change (mirrorStep 0)^[0 + 2] ((3 : ℚ) : ℝ) ≠ (mirrorStep 0)^[1 + 2] ((3 : ℚ) : ℝ)
  norm_num [mirrorStep]

def source : Registration arena (type_of% @corner_central_corner_conj) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @corner_central_corner_conj,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@corner_central_corner_conj) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks.corner_central_corner_conj.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks.Shape.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "domain",
        "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Shape

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks
