import D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoReal
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate.Common

/-! Source-realized audits of the two real conjugates module. The criterion for two real
conjugates reads the second conjugate `σ₂ lam` in the hypothesis `σ₁ lam ≠ σ₂ lam`; the
criterion for totally real conjugates above one with a norm bound reads the degree of the minimal
polynomial of `lam` over `ℚ` in the hypothesis that it is at least `2`. Both are witnessed by
`lam = 2` with the start `3`, which reaches `2` in one step and is not on the trivial list. -/

set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoReal
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoReal
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress (exists_conj_sqrt_two)
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
  (minpoly_lamS polyS_natDegree)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField Polynomial
open scoped Real

/-! ### The multiplier `2` and the start `3` -/

/-- The inclusion of `ℚ⟮lam⟯` in `ℝ`. -/
private def inclR (lam : ℝ) : ℚ⟮lam⟯ →+* ℝ := (ℚ⟮lam⟯).val.toRingHom

private theorem inclR_gen (lam : ℝ) : inclR lam (AdjoinSimple.gen ℚ lam) = lam :=
  AdjoinSimple.coe_gen ℚ lam

/-- The generator of `ℚ⟮2⟯` is the element `2`. -/
private theorem gen_two : AdjoinSimple.gen ℚ (2 : ℝ) = 2 :=
  (inclR 2).injective (by rw [inclR_gen, map_ofNat])

/-- The start `3` reaches `2` in one step under `mirrorStep 2`. -/
private theorem orbit_three : (mirrorStep 2)^[1] ((3 : ℚ) : ℝ) = 2 := by
  have c : (2 : ℝ) < ((3 : ℚ) : ℝ) := by norm_num
  simp only [Function.iterate_one, mirrorStep, c, ↓reduceIte]
  norm_num

/-- `3` is not on the trivial list. -/
private theorem rhs_three :
    ¬ ((3 : ℚ) = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * ((3 : ℚ) - 1) = 3 + 2) := by
  rintro (h | ⟨k, hk⟩)
  · norm_num at h
  · have h1 : ((8 * (-2 : ℤ) ^ k : ℤ) : ℚ) = 5 := by push_cast; linarith
    have h2 : 8 * (-2 : ℤ) ^ k = 5 := by exact_mod_cast h1
    omega

/-! ### `mirrorStep_hits_iff_of_two_real`: the second conjugate in `σ₁ lam ≠ σ₂ lam` -/

namespace TwoReal

/-- The constant `0`, which drops the hypothesis `σ₁ lam ≠ σ₂ lam` once `σ₁ lam > 1`. -/
private def rejected : Realization MirrorLineAddress.Face.family :=
  realize MirrorLineAddress.Face.family (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := MirrorLineAddress.Face.family
  Law R := ∀ {lam : ℝ} (σ₁ σ₂ : ℚ⟮lam⟯ →+* ℝ), 1 < σ₁ (AdjoinSimple.gen ℚ lam) →
    σ₁ (AdjoinSimple.gen ℚ lam) ≠ R.readout () lam σ₂ →
    2 ≤ 3 * (σ₁ (AdjoinSimple.gen ℚ lam) - 1) * (σ₂ (AdjoinSimple.gen ℚ lam) - 1) → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

/-- With the constant `0`, `lam = 2` and `σ₁ = σ₂` the inclusion pass every hypothesis
(`2 > 1`, `2 ≠ 0`, `3 (2 - 1) (2 - 1) = 3 ≥ 2`), and `3` reaches `2` in one step while it is not
on the trivial list. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hg := inclR_gen 2
  exact rhs_three ((h (lam := 2) (inclR 2) (inclR 2) (by rw [hg]; norm_num)
    (by simp only [rejected, realize]; rw [hg]; norm_num) (by rw [hg]; norm_num) 3).1
    ⟨1, Or.inr orbit_three⟩)

/-- The inclusion and the conjugate embedding of `ℚ⟮√2⟯` send `√2` to different values. -/
private theorem dependence : ObservationalDependence MirrorLineAddress.Face.family
    MirrorLineAddress.Face.actual := by
  intro _
  obtain ⟨σ, hσ⟩ := exists_conj_sqrt_two
  refine ⟨√2, inclR √2, σ, fun he => ?_⟩
  change inclR √2 (AdjoinSimple.gen ℚ (√2 : ℝ)) = σ (AdjoinSimple.gen ℚ (√2 : ℝ)) at he
  have h1 : inclR √2 (AdjoinSimple.gen ℚ (√2 : ℝ)) = √2 := inclR_gen √2
  have hpos : (0 : ℝ) < √2 := by positivity
  linarith

def source : Registration arena (type_of% @mirrorStep_hits_iff_of_two_real) where
  actual := MirrorLineAddress.Face.actual
  bridge := by simp only [MirrorLineAddress.Face.actual, realize]
  variation := ⟨by simpa only [arena, MirrorLineAddress.Face.actual, realize] using
      @mirrorStep_hits_iff_of_two_real,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law
    MirrorLineAddress.Face.actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_two_real) (Realization MirrorLineAddress.Face.family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoReal.mirrorStep_hits_iff_of_two_real.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoReal.TwoReal.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize MirrorLineAddress.Face.family MirrorLineAddress.Face.actual.readout
    MirrorLineAddress.Face.actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoReal
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TwoReal

/-! ### `mirrorStep_hits_iff_of_totally_real`: the degree in `2 ≤ deg` -/

namespace TotallyReal

/-- No parameter. State: the number `lam`. Observation: the degree of its minimal polynomial over
`ℚ`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℕ)

/-- The degree of the minimal polynomial of `lam` over `ℚ`. -/
def actual : Realization family :=
  realize family (fun _ _ lam => (minpoly ℚ lam).natDegree) (fun e => nomatch e)

/-- The constant `2`, which drops the hypothesis on the degree. -/
private def rejected : Realization family :=
  realize family (fun _ _ _ => 2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ},
    (2 / 3 : ℚ) ^ (minpoly ℚ lam).natDegree ≤ Algebra.norm ℚ (AdjoinSimple.gen ℚ lam - 1) ^ 2 →
    2 ≤ R.readout () () lam →
    (∀ σ : ℚ⟮lam⟯ →+* ℂ,
      (σ (AdjoinSimple.gen ℚ lam)).im = 0 ∧ 1 < (σ (AdjoinSimple.gen ℚ lam)).re) → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

/-- With the constant `2`, `lam = 2`, of degree `1`, passes every hypothesis: the norm of
`2 - 1 = 1` is `1` and `(2/3)^d ≤ 1`, and every embedding of `ℚ⟮2⟯ = ℚ` into `ℂ` sends `2` to the
real number `2 > 1`. The start `3` reaches `2` in one step while it is not on the trivial list. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hnorm : (2 / 3 : ℚ) ^ (minpoly ℚ (2 : ℝ)).natDegree ≤
      Algebra.norm ℚ (AdjoinSimple.gen ℚ (2 : ℝ) - 1) ^ 2 := by
    rw [gen_two, show (2 : ℚ⟮(2 : ℝ)⟯) - 1 = 1 by norm_num, map_one, one_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  refine rhs_three ((h (lam := 2) hnorm (by simp only [rejected, realize]; rfl) ?_ 3).1
    ⟨1, Or.inr orbit_three⟩)
  intro σ
  rw [gen_two, map_ofNat]
  norm_num

/-- `lam = 0` has degree `1` and `lam = 2 - √2` has degree `2`. -/
private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 2 - √2, ?_⟩
  change (minpoly ℚ (0 : ℝ)).natDegree ≠ (minpoly ℚ (2 - √2 : ℝ)).natDegree
  rw [minpoly.zero, minpoly_lamS, polyS_natDegree, natDegree_X]
  norm_num

def source : Registration arena (type_of% @mirrorStep_hits_iff_of_totally_real) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
      @mirrorStep_hits_iff_of_totally_real,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_totally_real) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoReal.mirrorStep_hits_iff_of_totally_real.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoReal.TotallyReal.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoReal
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TotallyReal

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoReal

end
