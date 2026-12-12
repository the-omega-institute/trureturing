import D5.S3.Quantum.AURICOmega.Subdivision.MirrorReturnLevels
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.Mechanism

/-! Source-realized audits of the return-level module. The level form reads the real coordinate
`p.1` in the condition at `t ≤ 2`; the two propagation statements read the real point `x`,
respectively `s`, as it enters the complex plane; the criterion on the levels and the explicit
region read the rational start `q` as it enters the mirror-line orbit. The two criteria are
witnessed by the multiplier `-∛9` with the conjugate `∛9 · (1 + i √3) / 2`. -/

set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorReturnLevels
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorReturnLevels
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorFirstReturn
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc (rhs_ten)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField Polynomial Metric

/-! ### The multiplier `-∛9` and a non-real conjugate -/

/-- The real cube root of `9`. -/
private def cr : ℝ := (9 : ℝ) ^ ((3 : ℕ)⁻¹ : ℝ)

private theorem cr_cube : cr ^ 3 = 9 := Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)

private theorem cr_pos : 0 < cr := Real.rpow_pos_of_pos (by norm_num) _

private theorem two_le_cr : 2 ≤ cr := by
  by_contra h
  push Not at h
  nlinarith [cr_cube, cr_pos, mul_pos cr_pos cr_pos]

/-- The minimal polynomial `X ^ 3 + 9` of `-∛9`. -/
private def polyC : ℚ[X] := X ^ 3 - C (-9)

private theorem polyC_monic : polyC.Monic := monic_X_pow_sub_C _ (by norm_num)

private theorem polyC_irreducible : Irreducible polyC := by
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_three fun b hb => ?_
  have hx : ((-b : ℚ) : ℝ) ^ 3 = ((9 : ℤ) : ℝ) := by
    have : (-b) ^ 3 = (9 : ℚ) := by linear_combination -hb
    exact_mod_cast this
  refine (irrational_nrt_of_notint_nrt 3 9 hx ?_ (by norm_num)) ⟨-b, rfl⟩
  rintro ⟨z, hz⟩
  rw [hz] at hx
  have hz3 : z ^ 3 = 9 := by exact_mod_cast hx
  rcases le_or_gt z 2 with h | h
  · nlinarith [sq_nonneg z, sq_nonneg (z + 1)]
  · have : 3 ≤ z := h
    nlinarith [sq_nonneg z]

private theorem aeval_polyC : aeval (-cr) polyC = 0 := by
  simp only [polyC, map_sub, map_pow, aeval_X, aeval_C, eq_ratCast]
  push_cast
  linear_combination -cr_cube

private theorem isIntegral_lamC : IsIntegral ℚ (-cr) :=
  ⟨polyC, polyC_monic, by rw [← aeval_def]; exact aeval_polyC⟩

private theorem minpoly_lamC : minpoly ℚ (-cr) = polyC :=
  (minpoly.eq_of_irreducible_of_monic polyC_irreducible aeval_polyC polyC_monic).symm

/-- The conjugate `∛9 · (1 + i √3) / 2` of `-∛9`. -/
private def yC : ℂ := ⟨cr / 2, cr * √3 / 2⟩

private theorem sqrt_three_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private theorem yC_quad : yC ^ 2 - (cr : ℂ) * yC + (cr : ℂ) ^ 2 = 0 := by
  apply Complex.ext
  · simp only [yC, sq, Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re]
    nlinarith [sqrt_three_sq]
  · simp only [yC, sq, Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im]
    ring

private theorem yC_cube : yC ^ 3 = -9 := by
  have h9 : (cr : ℂ) ^ 3 = 9 := by exact_mod_cast cr_cube
  linear_combination (yC + (cr : ℂ)) * yC_quad - h9

private theorem yC_mem : yC ∈ (minpoly ℚ (-cr)).aroots ℂ := by
  rw [mem_aroots]
  refine ⟨minpoly.ne_zero isIntegral_lamC, ?_⟩
  rw [minpoly_lamC]
  simp only [polyC, map_sub, map_pow, aeval_X, aeval_C, eq_ratCast]
  push_cast
  rw [yC_cube]; ring

/-- The embedding of `ℚ⟮-∛9⟯` that sends `-∛9` to `∛9 · (1 + i √3) / 2`. -/
private def sigC : ℚ⟮(-cr : ℝ)⟯ →+* ℂ :=
  ((algHomAdjoinIntegralEquiv ℚ (K := ℂ) isIntegral_lamC).symm ⟨yC, yC_mem⟩).toRingHom

private theorem sigC_gen : sigC (AdjoinSimple.gen ℚ (-cr : ℝ)) = yC :=
  algHomAdjoinIntegralEquiv_symm_apply_gen ℚ isIntegral_lamC _

private theorem yC_re : yC.re = cr / 2 := rfl

private theorem yC_im : yC.im = cr * √3 / 2 := rfl

private theorem norm_yC : ‖yC‖ = cr := by
  have h : ‖yC‖ ^ 2 = cr ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, yC_re, yC_im]
    nlinarith [sqrt_three_sq]
  exact (pow_left_inj₀ (norm_nonneg _) cr_pos.le two_ne_zero).1 h

private theorem norm_inv_yC : ‖yC⁻¹‖ ≤ 1 / 2 := by
  rw [norm_inv, norm_yC]
  rw [inv_le_comm₀ cr_pos (by norm_num)]
  linarith [two_le_cr]

/-- The one-disc set of `yC⁻¹`, an invariant set in the right half-plane. -/
private def UC : Set ℂ :=
  ⋃ k : ℕ, closedBall ((fun s : ℂ => yC⁻¹ * s + 2)^[k] 1) (‖yC⁻¹‖ ^ k)

private theorem UC_facts :
    (1 : ℂ) ∈ UC ∧ (2 : ℂ) ∈ UC ∧ (∀ s ∈ UC, (sigC (AdjoinSimple.gen ℚ (-cr : ℝ)))⁻¹ * s + 2 ∈ UC) ∧
      (∀ s ∈ UC, 2 / (s + 1) ∈ UC) ∧ ∀ s ∈ UC, 0 ≤ s.re := by
  obtain ⟨h1, h2, hh, hc, hre⟩ :=
    oneDisc_invariant yC⁻¹ (oneDisc_of_norm_le_half _ norm_inv_yC) (U := UC) rfl
  refine ⟨h1, h2, ?_, hc, fun s hs => ?_⟩
  · rw [sigC_gen]; exact hh
  · rcases hre s hs with h | rfl
    · exact h.le
    · simp

/-- The thresholds of the multiplier `-∛9` stay in `[0, 2]`. -/
private theorem returnLevel_mem (k : ℕ) :
    0 ≤ returnLevel (-cr) k ∧ returnLevel (-cr) k ≤ 2 := by
  induction k with
  | zero => exact ⟨le_rfl, by norm_num [returnLevel]⟩
  | succ k ih =>
    have e : returnLevel (-cr) (k + 1) = 2 - returnLevel (-cr) k / cr := by
      unfold returnLevel
      rw [Function.iterate_succ_apply', inv_neg]
      ring
    have h1 : returnLevel (-cr) k / cr ≤ 1 := by
      rw [div_le_one cr_pos]; linarith [two_le_cr]
    have h0 : 0 ≤ returnLevel (-cr) k / cr := div_nonneg ih.1 cr_pos.le
    rw [e]
    constructor <;> linarith

/-! ### `firstReturnOutside_iff_levels`: the real coordinate -/

namespace Levels

/-- No parameter. State: the pair. Observation: its real coordinate. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ × ℂ) (fun _ => ℝ)

/-- The real coordinate `p.1`. -/
def actual : Realization family :=
  realize family (fun _ _ p => p.1) (fun e => nomatch e)

/-- The constant `3`, which makes the condition at `t ≤ 2` vacuous. -/
private def rejected : Realization family :=
  realize family (fun _ _ _ => (3 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ}, 0 < lam → ∀ {y : ℂ}, y ≠ 0 → ∀ (p : ℝ × ℂ),
    FirstReturnOutside lam y p ↔
      (R.readout () () p ≤ 2 → 1 < ‖p.2 - 1‖) ∧
      ∀ k : ℕ, returnLevel lam (k + 1) < p.1 → p.1 ≤ returnLevel lam (k + 2) →
        ‖y⁻¹‖ ^ (k + 1) < ‖p.2 - levelCentre y (k + 1)‖

/-- With the constant `3`, the multiplier `1`, `y = 1` and the pair `(1, 1)`: the right side
holds, since `returnLevel 1 (k + 1) ≥ 2`; the left side fails at the return `j = 0`, where
`‖1 - 1‖ = 0`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hl : ∀ k : ℕ, 0 ≤ returnLevel 1 k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      unfold returnLevel at ih ⊢
      rw [Function.iterate_succ_apply', inv_one, one_mul]
      linarith
  have hr := (h (lam := 1) one_pos (y := 1) one_ne_zero ((1 : ℝ), (1 : ℂ))).2
    ⟨fun h3 => absurd h3 (by simp [rejected, realize]; norm_num), fun k hk _ => ?_⟩
  · have := hr 0 (fun i hi => absurd hi (Nat.not_lt_zero i)) (by norm_num)
    norm_num at this
  · exfalso
    have e : returnLevel 1 (k + 1) = returnLevel 1 k + 2 := by
      unfold returnLevel
      rw [Function.iterate_succ_apply', inv_one, one_mul]
    have := hl k
    simp only at hk
    linarith

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), ((0 : ℝ), (0 : ℂ)), ((1 : ℝ), (0 : ℂ)), ?_⟩
  change (0 : ℝ) ≠ 1
  norm_num

def source : Registration arena (type_of% @firstReturnOutside_iff_levels) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @firstReturnOutside_iff_levels,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@firstReturnOutside_iff_levels) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorReturnLevels.firstReturnOutside_iff_levels.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorReturnLevels.Levels.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorReturnLevels
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg", "domain", "fn",
        "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Levels

/-! ### `mirrorStep_hits_iff_of_returnLevels`: the rational start -/

namespace ReturnLevels

abbrev arena : Arena where
  signature := MirrorConjugateDisc.Ray.family
  Law R := ∀ {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ) {U : Set ℂ},
    (1 : ℂ) ∈ U → (2 : ℂ) ∈ U → (∀ s ∈ U, (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ U) →
    (∀ s ∈ U, 2 / (s + 1) ∈ U) → (∀ s ∈ U, 0 ≤ s.re) →
    (∀ (k : ℕ) (x : ℚ), returnLevel lam (k + 1) < lam * (x : ℝ) →
      lam * (x : ℝ) ≤ returnLevel lam (k + 2) →
      ‖(σ (AdjoinSimple.gen ℚ lam))⁻¹‖ ^ (k + 1) <
        ‖σ (AdjoinSimple.gen ℚ lam) * (((x : ℚ) : ℝ) : ℂ) -
          levelCentre (σ (AdjoinSimple.gen ℚ lam)) (k + 1)‖) →
    (∀ s : ℚ, lam ≤ (s : ℝ) → (s : ℝ) ≤ 3 * lam →
      ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 ≤ (s : ℝ) * (σ (AdjoinSimple.gen ℚ lam)).re →
      ‖σ (AdjoinSimple.gen ℚ lam)‖ < ‖(((s : ℚ) : ℝ) : ℂ) - 2 * σ (AdjoinSimple.gen ℚ lam)‖) →
    (∀ (k : ℕ) (s : ℚ), 3 * lam + returnLevel lam k < (s : ℝ) →
      (s : ℝ) ≤ 3 * lam + returnLevel lam (k + 1) →
      ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 ≤ (s : ℝ) * (σ (AdjoinSimple.gen ℚ lam)).re →
      ‖(σ (AdjoinSimple.gen ℚ lam))⁻¹‖ ^ k <
        ‖(((s : ℚ) : ℝ) : ℂ) - 3 * σ (AdjoinSimple.gen ℚ lam) -
          levelCentre (σ (AdjoinSimple.gen ℚ lam)) k‖) → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (R.readout () () q) = 1 ∨
      (mirrorStep lam)^[n] (q : ℝ) = 2) ↔ q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

/-- With the constant start `1`, the multiplier `-∛9`, its conjugate `∛9 · (1 + i √3) / 2` and
`U` its one-disc set pass every hypothesis: the ray condition holds because the conjugate has
positive real part and the real ray only meets the levels for `x ≤ 0`, where the level discs lie
in the half-plane `Re > ‖y⁻¹‖ ^ (k + 1)`; the other two are vacuous for a negative multiplier;
and `10` would be on the trivial list. -/
theorem rejected_law : ¬ arena.Law MirrorConjugateDisc.Ray.rejected := by
  intro h
  obtain ⟨h1, h2, hh, hc, hre⟩ := UC_facts
  have H := oneDisc_of_norm_le_half _ norm_inv_yC
  refine rhs_ten ((h (lam := -cr) sigC (U := UC) h1 h2 hh hc hre ?_ ?_ ?_ 10).1
    ⟨0, Or.inl (by simp [MirrorConjugateDisc.Ray.rejected, realize])⟩)
  · intro k x0 hk _
    generalize ((x0 : ℚ) : ℝ) = x at hk ⊢
    rw [sigC_gen]
    have hx : x ≤ 0 := by
      by_contra hx
      push Not at hx
      have := (returnLevel_mem (k + 1)).1
      nlinarith [cr_pos]
    have hD := H (k + 1) (by omega)
    have hre' : (yC * (x : ℂ) - levelCentre yC (k + 1)).re =
        cr / 2 * x - ((fun s : ℂ => yC⁻¹ * s + 2)^[k + 1] 1).re := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, yC_re, levelCentre]
    have hn := Complex.abs_re_le_norm (yC * (x : ℂ) - levelCentre yC (k + 1))
    have hneg := neg_abs_le (yC * (x : ℂ) - levelCentre yC (k + 1)).re
    have : cr / 2 * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [cr_pos]) hx
    linarith
  · intro s0 hs1 hs3
    generalize ((s0 : ℚ) : ℝ) = s at hs1 hs3
    exfalso
    linarith [cr_pos]
  · intro k s0 _ hs2 hms
    generalize ((s0 : ℚ) : ℝ) = s at hs2 hms
    exfalso
    rw [sigC_gen, norm_yC, yC_re] at hms
    have := (returnLevel_mem (k + 1)).2
    nlinarith [cr_pos, two_le_cr]

def source : Registration arena (type_of% @mirrorStep_hits_iff_of_returnLevels) where
  actual := MirrorConjugateDisc.Ray.actual
  bridge := by simp only [MirrorConjugateDisc.Ray.actual, realize]
  variation := ⟨by simpa only [arena, MirrorConjugateDisc.Ray.actual, realize] using
      @mirrorStep_hits_iff_of_returnLevels,
    MirrorConjugateDisc.Ray.rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law
    MirrorConjugateDisc.Ray.actual MirrorConjugateDisc.Ray.rejected rejected_law
  dependence := MirrorConjugateDisc.Ray.dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_returnLevels) (Realization MirrorConjugateDisc.Ray.family) Unit Unit
    where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorReturnLevels.mirrorStep_hits_iff_of_returnLevels.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorReturnLevels.ReturnLevels.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorReturnLevels
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "arg", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReturnLevels

/-! ### `rayLevel_of_norm`: the real point on the ray -/

namespace RayNorm

/-- No parameter. State: the real point `x`. Observation: `x` as a complex number. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℂ)

/-- The real point `x` in the complex plane. -/
def actual : Realization family :=
  realize family (fun _ _ x => (x : ℂ)) (fun e => nomatch e)

/-- The constant point `0`. -/
private def rejected : Realization family :=
  realize family (fun _ _ _ => (0 : ℂ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ}, 0 < lam → ∀ {y : ℂ}, lam ≤ ‖y‖ → ∀ (J : ℕ),
    ‖levelCentre y (J + 1)‖ + ‖y⁻¹‖ ^ (J + 1) ≤ ‖y‖ / lam * returnLevel lam (J + 1) →
    ∀ {k : ℕ}, J ≤ k → ∀ {x : ℝ}, returnLevel lam (k + 1) < lam * x →
    ‖y⁻¹‖ ^ (k + 1) < ‖y * R.readout () () x - levelCentre y (k + 1)‖

/-- With the constant point `0`, the multiplier `1/2`, `y = -1/2`, `J = k = 0` and `x = 5`: the
centre `levelCentre y 1 = -2 + 2` is `0`, the norm bound reads `0 + 2 ≤ 1 * 2`, and the
conclusion would ask for `2 < ‖0 - 0‖`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc : levelCentre (-1 / 2 : ℂ) 1 = 0 := by
    simp only [levelCentre, Function.iterate_one]; norm_num
  have hn : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hl : returnLevel (1 / 2 : ℝ) 1 = 2 := by
    simp only [returnLevel, Function.iterate_one]; norm_num
  have := h (lam := 1 / 2) (by norm_num) (y := -1 / 2) (by rw [hn]) 0
    (by rw [zero_add, hc, hl, hn, norm_zero, norm_inv, hn]; norm_num) (k := 0) le_rfl
    (x := 5) (by rw [zero_add, hl]; norm_num)
  rw [zero_add, hc, norm_inv, hn] at this
  simp [rejected, realize] at this
  norm_num at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change ((0 : ℝ) : ℂ) ≠ ((1 : ℝ) : ℂ)
  norm_num

def source : Registration arena (type_of% @rayLevel_of_norm) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @rayLevel_of_norm,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rayLevel_of_norm) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorReturnLevels.rayLevel_of_norm.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorReturnLevels.RayNorm.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorReturnLevels
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RayNorm

/-! ### `centralLevel_of_re`: the real point on the real ray -/

namespace CentralRe

/-- The constant point `0`. -/
private def rejected : Realization RayNorm.family :=
  realize RayNorm.family (fun _ _ _ => (0 : ℂ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := RayNorm.family
  Law R := ∀ {lam : ℝ}, 0 < lam → ∀ {y : ℂ}, lam ≤ ‖y‖ → ∀ (K : ℕ),
    lam ^ K ≤ ‖y‖ ^ (K + 1) →
    (3 * y + levelCentre y K).re + ‖y⁻¹‖ ^ K ≤ 3 * lam + returnLevel lam K →
    ∀ {k : ℕ}, K ≤ k → ∀ {s : ℝ}, 3 * lam + returnLevel lam k < s →
    ‖y⁻¹‖ ^ k < ‖R.readout () () s - 3 * y - levelCentre y k‖

/-- With the constant point `0`, the multiplier `1/4`, `y = -1/2`, `K = k = 1` and `s = 3`: the
centre `levelCentre y 1` is `0`, the hypotheses read `1/4 ≤ 1/2`, `1/4 ≤ 1/4` and
`-3/2 + 2 ≤ 3/4 + 2`, and the conclusion would ask for `2 < ‖0 + 3/2 - 0‖`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc : levelCentre (-1 / 2 : ℂ) 1 = 0 := by
    simp only [levelCentre, Function.iterate_one]; norm_num
  have hn : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hl : returnLevel (1 / 4 : ℝ) 1 = 2 := by
    simp only [returnLevel, Function.iterate_one]; norm_num
  have hre : (3 * (-1 / 2 : ℂ) + 0).re = -3 / 2 := by norm_num
  have := h (lam := 1 / 4) (by norm_num) (y := -1 / 2) (by rw [hn]; norm_num) 1
    (by rw [hn]; norm_num) (by rw [hc, hre, norm_inv, hn, hl]; norm_num) (k := 1) le_rfl
    (s := 3) (by rw [hl]; norm_num)
  rw [hc, norm_inv, hn] at this
  simp [rejected, realize] at this
  norm_num at this

def source : Registration arena (type_of% @centralLevel_of_re) where
  actual := RayNorm.actual
  bridge := by simp only [RayNorm.actual, realize]
  variation := ⟨by simpa only [arena, RayNorm.actual, realize] using @centralLevel_of_re,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law RayNorm.actual rejected
    rejected_law
  dependence := RayNorm.dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@centralLevel_of_re) (Realization RayNorm.family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorReturnLevels.centralLevel_of_re.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorReturnLevels.CentralRe.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize RayNorm.family RayNorm.actual.readout RayNorm.actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorReturnLevels
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CentralRe

/-! ### `mirrorStep_hits_iff_of_levelRegion`: the rational start -/

namespace LevelRegion

abbrev arena : Arena where
  signature := MirrorConjugateDisc.Ray.family
  Law R := ∀ {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ) {U : Set ℂ},
    (1 : ℂ) ∈ U → (2 : ℂ) ∈ U → (∀ s ∈ U, (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ U) →
    (∀ s ∈ U, 2 / (s + 1) ∈ U) → (∀ s ∈ U, 0 ≤ s.re) →
    (lam * (1 + ‖σ (AdjoinSimple.gen ℚ lam)‖) ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 ∨
      (lam ^ 2 * (1 + ‖σ (AdjoinSimple.gen ℚ lam)‖) ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 3 ∧
        ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 < 2 * |(σ (AdjoinSimple.gen ℚ lam)).im| *
          (‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 + (σ (AdjoinSimple.gen ℚ lam)).re))) →
    (3 * lam * (σ (AdjoinSimple.gen ℚ lam)).re < ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 ∨
      ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 < 4 * (σ (AdjoinSimple.gen ℚ lam)).im ^ 2 ∨
      (3 * lam ≤ 2 * (σ (AdjoinSimple.gen ℚ lam)).re ∧
        ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 <
          (2 * (σ (AdjoinSimple.gen ℚ lam)).re - 3 * lam) ^ 2 +
            4 * (σ (AdjoinSimple.gen ℚ lam)).im ^ 2)) →
    ‖σ (AdjoinSimple.gen ℚ lam)‖ <
      |(σ (AdjoinSimple.gen ℚ lam)).im| * (3 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 - 1) →
    (lam * (σ (AdjoinSimple.gen ℚ lam)).re *
        (3 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 4 + 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 +
          2 * (σ (AdjoinSimple.gen ℚ lam)).re) ≤
        (3 * lam ^ 2 + 2) * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 4 ∨
      (‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 < |(σ (AdjoinSimple.gen ℚ lam)).im| *
          (3 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 4 - 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 -
            2 * (σ (AdjoinSimple.gen ℚ lam)).re) ∧
        lam ^ 2 * (3 * (σ (AdjoinSimple.gen ℚ lam)).re * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 3 +
            2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 + 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ + 2) ≤
          ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 3 * (3 * lam ^ 3 + 2 * lam + 2))) → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (R.readout () () q) = 1 ∨
      (mirrorStep lam)^[n] (q : ℝ) = 2) ↔ q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

/-- With the constant start `1`, the multiplier `-∛9`, its conjugate `y = ∛9 · (1 + i √3) / 2`
(`‖y‖ = ∛9 ≥ 2`, `Re y = ∛9 / 2`, `Im y = ∛9 √3 / 2`) and `U` its one-disc set pass every
hypothesis: the first case of `hray`, `hcen` and `hdeep` holds because the multiplier is negative
and `Re y > 0`, and `hI` reads `∛9 < (∛9 √3 / 2) (3 ∛9 ^ 2 - 1)`; and `10` would be on the
trivial list. -/
theorem rejected_law : ¬ arena.Law MirrorConjugateDisc.Ray.rejected := by
  intro h
  obtain ⟨h1, h2, hh, hc, hre⟩ := UC_facts
  have hc0 := cr_pos
  have hc2 := two_le_cr
  have hs3 : (1.7 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs0 : 0 < √3 := by positivity
  refine rhs_ten ((h (lam := -cr) sigC (U := UC) h1 h2 hh hc hre ?_ ?_ ?_ ?_ 10).1
    ⟨0, Or.inl (by simp [MirrorConjugateDisc.Ray.rejected, realize])⟩) <;>
    simp only [sigC_gen, norm_yC, yC_re, yC_im]
  · left; nlinarith
  · left; nlinarith
  · rw [abs_of_pos (div_pos (mul_pos hc0 hs0) two_pos)]
    have h12 : (0 : ℝ) ≤ 3 * cr ^ 2 - 12 := by nlinarith
    nlinarith [mul_nonneg (mul_pos hc0 hs0).le h12, mul_lt_mul_of_pos_left hs3 hc0]
  · left
    have h4 := pow_pos hc0 4
    have h2 := pow_pos hc0 2
    have : 0 ≤ cr * (cr / 2) * (3 * cr ^ 4 + 2 * cr ^ 2 + 2 * (cr / 2)) :=
      mul_nonneg (mul_nonneg hc0.le (by linarith)) (by nlinarith)
    have : 0 ≤ (3 * (-cr) ^ 2 + 2) * cr ^ 4 := mul_nonneg (by nlinarith) h4.le
    nlinarith

def source : Registration arena (type_of% @mirrorStep_hits_iff_of_levelRegion) where
  actual := MirrorConjugateDisc.Ray.actual
  bridge := by simp only [MirrorConjugateDisc.Ray.actual, realize]
  variation := ⟨by simpa only [arena, MirrorConjugateDisc.Ray.actual, realize] using
      @mirrorStep_hits_iff_of_levelRegion,
    MirrorConjugateDisc.Ray.rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law
    MirrorConjugateDisc.Ray.actual MirrorConjugateDisc.Ray.rejected rejected_law
  dependence := MirrorConjugateDisc.Ray.dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_levelRegion) (Realization MirrorConjugateDisc.Ray.family) Unit Unit
    where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorReturnLevels.mirrorStep_hits_iff_of_levelRegion.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorReturnLevels.LevelRegion.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorReturnLevels
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "arg", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LevelRegion

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorReturnLevels

end
