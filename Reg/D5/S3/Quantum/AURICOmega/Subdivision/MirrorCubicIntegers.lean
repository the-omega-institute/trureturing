import D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.Mechanism
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate.Common
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscExact

/-! Source-realized audits of the cubic integer module. The classification reads the real
conjugate `σ lam` in the hypothesis that every real conjugate is below `1`; the radius form of the
left half-plane criterion reads the rational start `q` as it enters the mirror-line orbit; the
lemma on roots and embeddings reads the number `lam` in the hypothesis that it is integral over
`ℤ`. The classification is witnessed by `2 - √2` with the start `28/13`, the radius form by the
multiplier `-2`, and the lemma on roots by `lam = 1/2` with the root `0`. -/

set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc (rhs_ten)
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress (exists_conj_sqrt_two)
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions (not_isIntegral_half)
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
  (minpoly_lamS polyS_natDegree orbit_start rhs_start)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField Polynomial
open scoped Real

universe u

/-! ### `mirrorStep_hits_iff_of_cubic`: the real conjugate -/

namespace Cubic

/-- The constant `0`, which drops the hypothesis on the real conjugates. -/
private def rejected : Realization MirrorLineAddress.Face.family :=
  realize MirrorLineAddress.Face.family (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := MirrorLineAddress.Face.family
  Law R := ∀ {lam : ℝ}, IsIntegral ℤ lam → (minpoly ℚ lam).natDegree ≤ 3 →
    (∀ σ : ℚ⟮lam⟯ →+* ℝ, R.readout () lam σ < 1) → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

/-- `2 - √2` is a root of the monic `X ^ 2 - 4 X + 2` over `ℤ`. -/
private theorem isIntegral_lamS : IsIntegral ℤ (2 - √2 : ℝ) := by
  refine ⟨X ^ 2 - C 4 * X + C 2, by monicity!, ?_⟩
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat, algebraMap_int_eq,
    eq_intCast, Int.cast_ofNat]
  linear_combination h2

/-- With the constant `0`, the multiplier `2 - √2`, an algebraic integer of degree `2` with the
real conjugate `2 + √2`, passes every hypothesis, and `28/13` reaches `2` in five steps while it is
not on the trivial list. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact rhs_start ((h (lam := 2 - √2) isIntegral_lamS
    (by rw [minpoly_lamS, polyS_natDegree]; norm_num)
    (fun _ => by simp [rejected, realize]) (28/13)).1 ⟨5, Or.inr orbit_start⟩)

/-- The inclusion of `ℚ⟮lam⟯` in `ℝ`. -/
private def inclR (lam : ℝ) : ℚ⟮lam⟯ →+* ℝ := (ℚ⟮lam⟯).val.toRingHom

/-- The inclusion and the conjugate embedding of `ℚ⟮√2⟯` send `√2` to different values. -/
private theorem dependence : ObservationalDependence MirrorLineAddress.Face.family
    MirrorLineAddress.Face.actual := by
  intro _
  obtain ⟨σ, hσ⟩ := exists_conj_sqrt_two
  refine ⟨√2, inclR √2, σ, fun he => ?_⟩
  change inclR √2 (AdjoinSimple.gen ℚ (√2 : ℝ)) = σ (AdjoinSimple.gen ℚ (√2 : ℝ)) at he
  have h1 : inclR √2 (AdjoinSimple.gen ℚ (√2 : ℝ)) = √2 := AdjoinSimple.coe_gen ℚ (√2 : ℝ)
  have hpos : (0 : ℝ) < √2 := by positivity
  linarith

def source : Registration arena (type_of% @mirrorStep_hits_iff_of_cubic) where
  actual := MirrorLineAddress.Face.actual
  bridge := by simp only [MirrorLineAddress.Face.actual, realize]
  variation := ⟨by simpa only [arena, MirrorLineAddress.Face.actual, realize] using
      @mirrorStep_hits_iff_of_cubic,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law
    MirrorLineAddress.Face.actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_cubic) (Realization MirrorLineAddress.Face.family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers.mirrorStep_hits_iff_of_cubic.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers.Cubic.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "domain", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Cubic

/-! ### `mirrorStep_hits_iff_of_left`: the rational start -/

namespace Left

abbrev arena : Arena where
  signature := MirrorConjugateDisc.Ray.family
  Law R := ∀ {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ),
    (σ (AdjoinSimple.gen ℚ lam)).re ≤ 0 →
    1 + 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ < 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 3 → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (R.readout () () q) = 1 ∨
      (mirrorStep lam)^[n] (q : ℝ) = 2) ↔ q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

/-- With the constant start `1`, the multiplier `-2` and the real embedding: `y = -2` passes
`-2 ≤ 0` and `1 + 4 < 16`, and the rejected law would put `10` on the trivial list. -/
theorem rejected_law : ¬ arena.Law MirrorConjugateDisc.Ray.rejected := by
  intro h
  let σ : ℚ⟮(-2 : ℝ)⟯ →+* ℂ := Complex.ofRealHom.comp (algebraMap ℚ⟮(-2 : ℝ)⟯ ℝ)
  have hg : σ (AdjoinSimple.gen ℚ (-2 : ℝ)) = ((-2 : ℝ) : ℂ) := by
    simp only [σ, RingHom.comp_apply, AdjoinSimple.algebraMap_gen, Complex.ofRealHom_eq_coe]
  have hn : ‖((-2 : ℝ) : ℂ)‖ = 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; norm_num
  refine rhs_ten ((h (lam := -2) σ ?_ ?_ 10).1
    ⟨0, Or.inl (by simp [MirrorConjugateDisc.Ray.rejected, realize])⟩)
  · rw [hg, Complex.ofReal_re]; norm_num
  · rw [hg, hn]; norm_num

def source : Registration arena (type_of% @mirrorStep_hits_iff_of_left) where
  actual := MirrorConjugateDisc.Ray.actual
  bridge := by simp only [MirrorConjugateDisc.Ray.actual, realize]
  variation := ⟨by simpa only [arena, MirrorConjugateDisc.Ray.actual, realize] using
      @mirrorStep_hits_iff_of_left,
    MirrorConjugateDisc.Ray.rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law
    MirrorConjugateDisc.Ray.actual MirrorConjugateDisc.Ray.rejected rejected_law
  dependence := MirrorConjugateDisc.Ray.dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_left) (Realization MirrorConjugateDisc.Ray.family) Unit Unit
    where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers.mirrorStep_hits_iff_of_left.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers.Left.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "body",
        "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Left

/-! ### `exists_emb`: the number in the integrality hypothesis -/

namespace Emb

/-- No parameter. State: the number `lam`. Observation: the number itself. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

/-- The number `lam`. -/
def actual : Realization family :=
  realize family (fun _ _ lam => lam) (fun e => nomatch e)

/-- The constant `0`, which drops the integrality hypothesis. -/
private def rejected : Realization family :=
  realize family (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ}, IsIntegral ℤ (R.readout () () lam) → ∀ {F : Type u} [Field F]
    [Algebra ℚ F] (y : F), aeval y (minpoly ℤ lam) = 0 →
    ∃ σ : ℚ⟮lam⟯ →+* F, σ (AdjoinSimple.gen ℚ lam) = y

/-- With the constant `0`, `lam = 1/2`, `F = ULift ℚ` and `y = 0`: `1/2` is not integral over
`ℤ`, so its minimal polynomial over `ℤ` is `0` and every point is a root, but an embedding sends
the non-zero generator to a non-zero value. -/
theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hP : minpoly ℤ (1 / 2 : ℝ) = 0 := minpoly.eq_zero not_isIntegral_half
  obtain ⟨σ, hσ⟩ := h (lam := 1 / 2) (by simp only [rejected, realize]; exact isIntegral_zero)
    (F := ULift.{u} ℚ) 0 (by rw [hP, map_zero])
  have hg : AdjoinSimple.gen ℚ (1 / 2 : ℝ) ≠ 0 := fun h0 => by
    have := congrArg Subtype.val h0
    rw [AdjoinSimple.coe_gen] at this
    norm_num at this
  exact hg (σ.injective (hσ.trans (map_zero σ).symm))

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℝ) ≠ 1
  norm_num

def source : Registration arena.{u} (type_of% @exists_emb.{u}) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @exists_emb.{u},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_emb.{u}) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers.exists_emb.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers.Emb.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Emb

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers

end
