import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.Common

/-! Source-realized audits of the one-disc statements of the mirror conjugate disc module: the
one-disc union as a function of `τ`, the real start `q` as it enters the mirror-line orbit, the
real conjugate `-a`, the norm of `τ` in the explicit one-disc condition, and the real part of the
conjugate `σ lam` in the face form. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField Complex Metric Polynomial
open scoped Real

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

/-! ### `oneDisc_neg_real_iff`: the real conjugate `-a` -/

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
  Law R := ∀ (a : ℝ), OneDisc (R.readout () () a) ↔ a < 1

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := (h 0).2 one_pos 1 le_rfl
  simp [rejected, realize] at this
  norm_num at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change ((-(0 : ℝ) : ℝ) : ℂ) ≠ ((-(1 : ℝ) : ℝ) : ℂ)
  norm_num

def source : Registration arena (type_of% @oneDisc_neg_real_iff) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @oneDisc_neg_real_iff,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@oneDisc_neg_real_iff) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.oneDisc_neg_real_iff.__information_unit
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
      path := #["body", "fn", "arg", "arg"]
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

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
