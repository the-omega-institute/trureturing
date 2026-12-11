import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate.Common

/-! Source-realized audits of the classification statements of the large conjugate module: the
conjugate `σ lam` in the hypothesis that it is not real, on the mirror line and on the face. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc (inclC inclC_gen)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField
open scoped Real

/-- Parameter: the multiplier. State: the embedding. Observation: the conjugate `σ lam`. -/
abbrev conjFamily : Signature :=
  Reg.Support.UniverseSingleReadout.signature ℝ (fun lam => ℚ⟮lam⟯ →+* ℂ) (fun _ => ℂ)

/-- The image of the multiplier under the embedding. -/
def conjActual : Realization conjFamily :=
  realize conjFamily (fun _ lam σ => σ (AdjoinSimple.gen ℚ lam)) (fun e => nomatch e)

private def conjRejected : Realization conjFamily :=
  realize conjFamily (fun _ _ _ => Complex.I) (fun e => nomatch e)

/-- The inclusion and the conjugate embedding of `ℚ⟮2 - √2⟯` send `2 - √2` to different
values. -/
private theorem conjDependence : ObservationalDependence conjFamily conjActual := by
  intro _
  refine ⟨2 - √2, inclC (2 - √2), conjS, ?_⟩
  change inclC (2 - √2) (AdjoinSimple.gen ℚ (2 - √2 : ℝ)) ≠
    conjS (AdjoinSimple.gen ℚ (2 - √2 : ℝ))
  rw [inclC_gen, conjS_gen]
  intro he
  have := Complex.ofReal_injective he
  have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  linarith

/-! ### `mirrorStep_hits_iff_of_large`: the conjugate -/

namespace Hits

abbrev arena : Arena where
  signature := conjFamily
  Law R := ∀ {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ), (R.readout () lam σ).im ≠ 0 →
    3 ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖ → 2 * lam ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖ → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

/-- With the constant value `I`, the real conjugate `2 + √2` of `2 - √2` passes every
hypothesis, and `28/13` reaches `2` while it is not on the trivial list. -/
theorem rejected_law : ¬ arena.Law conjRejected := by
  intro h
  exact rhs_start ((h (lam := 2 - √2) conjS (by simp [conjRejected, realize])
    three_le_norm_conjS two_mul_le_norm_conjS (28/13)).1 ⟨5, Or.inr orbit_start⟩)

def source : Registration arena (type_of% @mirrorStep_hits_iff_of_large) where
  actual := conjActual
  bridge := by simp only [conjActual, realize]
  variation := ⟨by simpa only [arena, conjActual, realize] using @mirrorStep_hits_iff_of_large,
    conjRejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law conjActual
    conjRejected rejected_law
  dependence := conjDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_large) (Realization conjFamily) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate.mirrorStep_hits_iff_of_large.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate.Hits.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize conjFamily conjActual.readout conjActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "domain", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Hits

/-! ### `face_hits_iff_of_large`: the conjugate -/

namespace Face

abbrev arena : Arena where
  signature := conjFamily
  Law R := ∀ {lam : ℝ}, 0 < lam → ∀ (σ : ℚ⟮lam⟯ →+* ℂ), (R.readout () lam σ).im ≠ 0 →
    3 ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖ → 2 * lam ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖ →
    ∀ {a b : ℝ}, 0 < a → 0 < b → (∃ q : ℚ, a / b = q) →
    ∀ {P : ℝ × ℝ × ℝ}, (P = (a, b, b) ∨ P = (b, a, b) ∨ P = (b, b, a)) →
    ((∃ n : ℕ, IsVertex ((faceStep (1 / lam))^[n] P) ∨ IsCentre ((faceStep (1 / lam))^[n] P)) ↔
      a = b ∨ ∃ k : ℕ, 4 * (-2) ^ k * (a - b) = a + 2 * b)

/-- With the constant value `I`, the real conjugate `2 + √2` of `2 - √2` passes every
hypothesis, and the face point `(28, 13, 13)` reaches a vertex or the centre, because `28/13`
reaches `2` on the mirror line, while `28` and `13` fail the right-hand side. -/
theorem rejected_law : ¬ arena.Law conjRejected := by
  intro h
  have hlam : (0 : ℝ) < 2 - √2 := by linarith [sqrt_two_bounds.2]
  have hq : (28 : ℝ) / 13 = ((28/13 : ℚ) : ℝ) := by push_cast; ring
  have hface := (face_hits_iff_mirror hlam (a := 28) (b := 13) (by norm_num) (by norm_num)
    (P := (28, 13, 13)) (Or.inl rfl)).2 ⟨5, Or.inr (by rw [hq]; exact orbit_start)⟩
  rcases (h (lam := 2 - √2) hlam conjS (by simp [conjRejected, realize]) three_le_norm_conjS
    two_mul_le_norm_conjS (a := 28) (b := 13) (by norm_num) (by norm_num) ⟨28/13, hq⟩
    (P := (28, 13, 13)) (Or.inl rfl)).1 hface with h1 | ⟨k, hk⟩
  · norm_num at h1
  · have h1 : ((60 * (-2 : ℤ) ^ k : ℤ) : ℝ) = 54 := by push_cast; linarith
    have h2 : 60 * (-2 : ℤ) ^ k = 54 := by exact_mod_cast h1
    omega

def source : Registration arena (type_of% @face_hits_iff_of_large) where
  actual := conjActual
  bridge := by simp only [conjActual, realize]
  variation := ⟨by simpa only [arena, conjActual, realize] using @face_hits_iff_of_large,
    conjRejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law conjActual
    conjRejected rejected_law
  dependence := conjDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@face_hits_iff_of_large) (Realization conjFamily) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate.face_hits_iff_of_large.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate.Face.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize conjFamily conjActual.readout conjActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "domain", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Face

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
