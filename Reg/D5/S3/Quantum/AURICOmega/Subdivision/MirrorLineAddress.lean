import D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.FieldTheory.Minpoly.Field

/-! Source-realized audits of the mirror-line module. Each registration reads one quantity of the
public statement: the upper endpoint comparison of the conjugate region, the reading
`mirrorStep lam` in the clause `= 1` of the mirror-line classification, the ratio `a / b` at which
the clause `= 1` of the face reduction starts the mirror-line reading, the value `σ lam` in the
hypothesis of the face classification, the point reached from a start `u ≤ 0`, and the ratio
`a / b` in the form of the face classification with the mirror-line classification as a
hypothesis, and the point reached after `k` steps from a start on the trivial list. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField Polynomial

universe u v

/-- `ULift ℚ` as a linearly ordered field in every universe. -/
private instance (priority := low) uliftRatStrictOrderedRing :
    IsStrictOrderedRing (ULift.{v} ℚ) :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    .rfl .rfl

private abbrev Q := ULift.{u} ℚ

private def castQ : Q.{u} →+* ℝ := (Rat.castHom ℝ).comp ULift.ringEquiv.toRingHom

private theorem castQ_up (q : ℚ) : castQ.{u} (ULift.up q) = (q : ℝ) := rfl

private def liftQ : Q.{u} →+* Q.{v} :=
  ULift.ringEquiv.symm.toRingHom.comp ULift.ringEquiv.toRingHom

private theorem liftQ_up (q : ℚ) : liftQ.{u, v} (ULift.up q) = ULift.up q := rfl

namespace Region

set_option linter.checkUnivs false in
/-- Parameters: the source field, the ordered target field, the homomorphism and the region
constant `d`. State: the source element `t`. Observation: `d ≤ σ t`. -/
abbrev Params := Σ K : Type u, Σ _ : Field K, Σ L : Type v, Σ fL : Field L,
  Σ _ : LinearOrder L, Σ _ : (letI := fL; K →+* L), L

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params.{u, v} (fun p => p.1) (fun _ => Bool)

def actual : Realization family.{u, v} :=
  realize family (fun _ p s => letI := p.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2.1;
    decide (p.2.2.2.2.2.2 ≤ p.2.2.2.2.2.1 s)) (fun e => nomatch e)

def rejected : Realization family.{u, v} :=
  realize family (fun _ _ _ => false) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family.{u, v}
  Law r := ∀ {K : Type u} {L : Type v} [fK : Field K] [fL : Field L] [lo : LinearOrder L]
    [IsStrictOrderedRing L] (σ : K →+* L) (lam : K) {d : L}, 2 ≤ d →
    d ^ 2 ≤ -σ lam * (3 * d - 2) → ∀ {t₀ t : K}, (σ t₀ ≤ 2 / d - 1 ∨ d ≤ σ t₀) →
    Relation.ReflTransGen (fun x y : K => y = lam * (x - 2) ∨ y = 2 / x - 1) t₀ t →
    σ t ≤ 2 / d - 1 ∨ r.readout () ⟨K, fK, L, fL, lo, σ, d⟩ t = true

theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have := h (K := Q.{u}) (L := Q.{v}) liftQ (ULift.up (-10)) (d := ULift.up 3)
    (by change (2 : ℚ) ≤ 3; norm_num)
    (by change (3 : ℚ) ^ 2 ≤ -(-10) * (3 * 3 - 2); norm_num)
    (t₀ := ULift.up 3) (t := ULift.up 3)
    (Or.inr (by change (3 : ℚ) ≤ 3; norm_num)) Relation.ReflTransGen.refl
  simp only [rejected, realize, Bool.false_eq_true, or_false] at this
  change (3 : ℚ) ≤ 2 / 3 - 1 at this
  norm_num at this

theorem dependence : ObservationalDependence family.{u, v} actual := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance, Q.{v}, inferInstance, inferInstance, liftQ, ULift.up 3⟩,
    ULift.up 3, ULift.up 0, ?_⟩
  change decide ((3 : ℚ) ≤ 3) ≠ decide ((3 : ℚ) ≤ 0)
  decide

def source : Registration arena.{u, v} (type_of% @conj_region_of_reachable.{u, v}) where
  actual := actual
  bridge := by simp only [actual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [arena, actual, realize, decide_eq_true_eq] using
    @conj_region_of_reachable.{u, v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@conj_region_of_reachable.{u, v}) (Realization family.{u, v}) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress.conj_region_of_reachable.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress.Region.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family.{u, v} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
    definition := none
    coordinates := #[0, 1, 6, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Region

/-- `√2` is a root of the minimal polynomial `X ^ 2 - 2` of `√2` over `ℚ`. -/
private theorem minpoly_sqrt_two : minpoly ℚ (√2 : ℝ) = X ^ 2 - C 2 := by
  have hmon : (X ^ 2 - C 2 : ℚ[X]).Monic := by
    exact monic_X_pow_sub_C 2 (by norm_num)
  have hdeg : (X ^ 2 - C 2 : ℚ[X]).natDegree = 2 := by
    rw [natDegree_X_pow_sub_C]
  refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ hmon).symm
  · apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [hdeg]; decide
    · intro x hx
      simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
      apply irrational_sqrt_two
      refine ⟨|x|, ?_⟩
      rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
      congr 1
      exact_mod_cast hx
  · simp [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- An embedding of `ℚ⟮√2⟯` into the reals sending `√2` to `-√2`. -/
theorem exists_conj_sqrt_two :
    ∃ σ : ℚ⟮(√2 : ℝ)⟯ →+* ℝ, σ (AdjoinSimple.gen ℚ (√2 : ℝ)) < -1 := by
  have hint : IsIntegral ℚ (√2 : ℝ) := by
    refine ⟨X ^ 2 - C 2, monic_X_pow_sub_C 2 (by norm_num), ?_⟩
    simp [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hmem : (-√2 : ℝ) ∈ (minpoly ℚ (√2 : ℝ)).aroots ℝ := by
    rw [mem_aroots, minpoly_sqrt_two]
    refine ⟨X_pow_sub_C_ne_zero (by norm_num) 2, ?_⟩
    simp [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  refine ⟨((algHomAdjoinIntegralEquiv ℚ hint).symm ⟨-√2, hmem⟩ : ℚ⟮(√2 : ℝ)⟯ →ₐ[ℚ] ℝ), ?_⟩
  rw [RingHom.coe_coe, algHomAdjoinIntegralEquiv_symm_apply_gen]
  have : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

namespace Hits

/-- No parameters. State: the constant `lam`. Observation: the reading `mirrorStep lam` in the
clause `= 1`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

/-- The reading `mirrorStep lam` as a function of the constant. -/
def actual : Realization family :=
  realize family (fun _ _ lam => mirrorStep lam) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => fun _ : ℝ => (1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ}, (lam ≤ 0 ∨ ∃ σ : ℚ⟮lam⟯ →+* ℝ, σ (AdjoinSimple.gen ℚ lam) < -1) →
    ∀ (q : ℚ),
    (∃ n : ℕ, (R.readout () () lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

/-- With the constant reading `1`, the start `10` at `lam = 0` reaches `1` after one step,
while `10 = 1` fails and `36 (-2) ^ k = 12` has no solution. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := (h (lam := 0) (Or.inl le_rfl) 10).1 ⟨1, Or.inl (by simp [rejected, realize])⟩
  rcases this with h10 | ⟨k, hk⟩
  · norm_num at h10
  · have hk' : (-2 : ℚ) ^ k = 1 / 3 := by linarith
    have habs : (1 : ℚ) ≤ |(-2 : ℚ) ^ k| := by
      rw [abs_pow]; exact one_le_pow₀ (by norm_num)
    rw [hk'] at habs
    norm_num at habs

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  change mirrorStep 0 = mirrorStep 1 at h
  have := congrFun h 3
  norm_num [mirrorStep] at this

def source : Registration arena (type_of% @mirrorStep_hits_iff) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @mirrorStep_hits_iff,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress.mirrorStep_hits_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress.Hits.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body", "fn", "arg", "fn", "arg", "fn",
        "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Hits

namespace Reduction

/-- Parameter: the coordinate `a`. State: the coordinate `b`. Observation: the ratio `a / b`
at which the mirror-line reading of the clause `= 1` starts. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

/-- The ratio `a / b`. -/
def actual : Realization family :=
  realize family (fun _ a b => a / b) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ}, 0 < lam → ∀ {a b : ℝ}, 0 < a → 0 < b →
    ∀ {P : ℝ × ℝ × ℝ}, (P = (a, b, b) ∨ P = (b, a, b) ∨ P = (b, b, a)) →
    ((∃ n : ℕ, IsVertex ((faceStep (1 / lam))^[n] P) ∨ IsCentre ((faceStep (1 / lam))^[n] P)) ↔
      ∃ n : ℕ, (mirrorStep lam)^[n] (R.readout () a b) = 1 ∨ (mirrorStep lam)^[n] (a / b) = 2)

/-- With the constant ratio `1` the right side always holds, but at `lam = √2`, which has a
conjugate below `-1`, the direction `(3, 1, 1)` has no finite address by `face_hits_iff`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨σ, hσ⟩ := exists_conj_sqrt_two
  have hpos : (0 : ℝ) < √2 := by positivity
  have hface := (h hpos (a := 3) (b := 1) (by norm_num) one_pos (P := (3, 1, 1))
    (Or.inl rfl)).2 ⟨0, Or.inl (by simp [rejected, realize])⟩
  rcases (face_hits_iff hpos σ hσ (a := 3) (b := 1) (by norm_num) one_pos ⟨3, by norm_num⟩
    (P := (3, 1, 1)) (Or.inl rfl)).1 hface with h31 | ⟨k, hk⟩
  · norm_num at h31
  · have hk' : (-2 : ℝ) ^ k = 5 / 8 := by linarith
    have habs : (1 : ℝ) ≤ |(-2 : ℝ) ^ k| := by
      rw [abs_pow]; exact one_le_pow₀ (by norm_num)
    rw [hk'] at habs
    norm_num at habs

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨1, 1, 2, ?_⟩
  change (1 : ℝ) / 1 ≠ 1 / 2
  norm_num

def source : Registration arena (type_of% @face_hits_iff_mirror) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @face_hits_iff_mirror,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@face_hits_iff_mirror) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress.face_hits_iff_mirror.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress.Reduction.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg",
        "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reduction

namespace Face

/-- Parameter: the constant `lam`. State: the embedding `σ`. Observation: the value `σ lam`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ℝ (fun lam => ℚ⟮lam⟯ →+* ℝ) (fun _ => ℝ)

/-- The image of `lam` under the embedding. -/
def actual : Realization family :=
  realize family (fun _ lam σ => σ (AdjoinSimple.gen ℚ lam)) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => -2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ}, 0 < lam → ∀ (σ : ℚ⟮lam⟯ →+* ℝ), R.readout () lam σ < -1 →
    ∀ {a b : ℝ}, 0 < a → 0 < b → (∃ q : ℚ, a / b = q) → ∀ {P : ℝ × ℝ × ℝ},
    (P = (a, b, b) ∨ P = (b, a, b) ∨ P = (b, b, a)) →
    ((∃ n : ℕ, IsVertex ((faceStep (1 / lam))^[n] P) ∨ IsCentre ((faceStep (1 / lam))^[n] P)) ↔
      a = b ∨ ∃ k : ℕ, 4 * (-2) ^ k * (a - b) = a + 2 * b)

/-- The inclusion of `ℚ⟮lam⟯` in `ℝ`. -/
private def inclR (lam : ℝ) : ℚ⟮lam⟯ →+* ℝ := (ℚ⟮lam⟯).val.toRingHom

/-- With the constant value `-2`, the inclusion at `lam = 1` passes the hypothesis, and
`(3, 1, 1)` reaches the centre `(1, 1, 1)` in one step, while `8 (-2) ^ k = 5` has no
solution. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hstep : faceStep (1 / 1) ((3, 1, 1) : ℝ × ℝ × ℝ) = (1, 1, 1) := by
    have hc : (1 : ℝ) + 1 ≤ 3 := by norm_num
    simp only [faceStep, hc, ↓reduceIte]
    norm_num
  have := (h (lam := 1) one_pos (inclR 1) (by simp [rejected, realize]) (a := 3) (b := 1)
    (by norm_num) one_pos ⟨3, by norm_num⟩ (P := (3, 1, 1)) (Or.inl rfl)).1
    ⟨1, Or.inr (by rw [Function.iterate_one, hstep]; exact ⟨rfl, rfl⟩)⟩
  rcases this with h31 | ⟨k, hk⟩
  · norm_num at h31
  · have hk' : (-2 : ℝ) ^ k = 5 / 8 := by linarith
    have habs : (1 : ℝ) ≤ |(-2 : ℝ) ^ k| := by
      rw [abs_pow]; exact one_le_pow₀ (by norm_num)
    rw [hk'] at habs
    norm_num at habs

/-- The inclusion and the conjugate embedding of `ℚ⟮√2⟯` send `√2` to different values. -/
private theorem dependence : ObservationalDependence family actual := by
  intro _
  obtain ⟨σ, hσ⟩ := exists_conj_sqrt_two
  refine ⟨√2, inclR √2, σ, fun he => ?_⟩
  change inclR √2 (AdjoinSimple.gen ℚ (√2 : ℝ)) = σ (AdjoinSimple.gen ℚ (√2 : ℝ)) at he
  have h1 : inclR √2 (AdjoinSimple.gen ℚ (√2 : ℝ)) = √2 := AdjoinSimple.coe_gen ℚ (√2 : ℝ)
  have hpos : (0 : ℝ) < √2 := by positivity
  linarith

def source : Registration arena (type_of% @face_hits_iff) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @face_hits_iff,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@face_hits_iff) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress.face_hits_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress.Face.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Face

namespace Nonpos

/-- Parameters: the constant `lam` and the start `u`. State: the number of steps `n`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℕ) (fun _ => ℝ)

/-- The point reached from `u` after `n` steps of `mirrorStep lam`. -/
def actual : Realization family :=
  realize family (fun _ p n => (mirrorStep p.1)^[n] p.2) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (lam : ℝ) {u : ℝ}, u ≤ 0 → ∀ (n : ℕ), R.readout () ⟨lam, u⟩ n ≤ 0

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := h 0 (u := 0) le_rfl 0
  norm_num [rejected, realize] at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨0, -1⟩, 0, 1, ?_⟩
  change (mirrorStep 0)^[0] (-1 : ℝ) ≠ (mirrorStep 0)^[1] (-1 : ℝ)
  simp only [Function.iterate_zero, id_eq, Function.iterate_one, mirrorStep]
  norm_num

def source : Registration arena (type_of% @iterate_nonpos) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @iterate_nonpos,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@iterate_nonpos) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress.iterate_nonpos.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress.Nonpos.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Nonpos

namespace FaceOfMirror

/-- Parameter: the coordinate `a`. State: the coordinate `b`. Observation: the ratio `a / b`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

/-- The ratio `a / b`. -/
def actual : Realization family :=
  realize family (fun _ a b => a / b) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ}, 0 < lam → ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ {q : ℚ},
    R.readout () a b = q →
    ((∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2) →
    ∀ {P : ℝ × ℝ × ℝ}, (P = (a, b, b) ∨ P = (b, a, b) ∨ P = (b, b, a)) →
    ((∃ n : ℕ, IsVertex ((faceStep (1 / lam))^[n] P) ∨ IsCentre ((faceStep (1 / lam))^[n] P)) ↔
      a = b ∨ ∃ k : ℕ, 4 * (-2) ^ k * (a - b) = a + 2 * b)

/-- With the constant ratio `1`, the start `(4, 1, 1)` at `lam = 1 / 2` reaches the centre
`(2, 2, 2)` in one step, while `4 = 1` fails and `12 (-2) ^ k = 6` has no solution. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hcl : (∃ n : ℕ, (mirrorStep (1 / 2))^[n] ((1 : ℚ) : ℝ) = 1 ∨
      (mirrorStep (1 / 2))^[n] ((1 : ℚ) : ℝ) = 2) ↔
      (1 : ℚ) = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * ((1 : ℚ) - 1) = 1 + 2 :=
    ⟨fun _ => Or.inl rfl, fun _ => ⟨0, Or.inl (by simp)⟩⟩
  have hstep : faceStep (1 / (1 / 2)) ((4, 1, 1) : ℝ × ℝ × ℝ) = (2, 2, 2) := by
    have hc : (1 : ℝ) + 1 ≤ 4 := by norm_num
    simp only [faceStep, hc, ↓reduceIte]
    norm_num
  have := (h (lam := 1 / 2) (by norm_num) (a := 4) (b := 1) (by norm_num) one_pos (q := 1)
    (by simp [rejected, realize]) hcl (P := (4, 1, 1)) (Or.inl rfl)).1
    ⟨1, Or.inr (by rw [Function.iterate_one, hstep]; exact ⟨rfl, rfl⟩)⟩
  rcases this with h41 | ⟨k, hk⟩
  · norm_num at h41
  · have hk' : (-2 : ℝ) ^ k = 1 / 2 := by linarith
    have habs : (1 : ℝ) ≤ |(-2 : ℝ) ^ k| := by
      rw [abs_pow]; exact one_le_pow₀ (by norm_num)
    rw [hk'] at habs
    norm_num at habs

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨1, 1, 2, ?_⟩
  change (1 : ℝ) / 1 ≠ 1 / 2
  norm_num

def source : Registration arena (type_of% @face_hits_iff_of_mirror_hits_iff) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
    @face_hits_iff_of_mirror_hits_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@face_hits_iff_of_mirror_hits_iff) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress.face_hits_iff_of_mirror_hits_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress.FaceOfMirror.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FaceOfMirror

namespace TwoReach

/-- Parameters: the constant `lam` and the number of steps `k`. State: the start `u`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, ℕ) (fun _ => ℝ) (fun _ => ℝ)

/-- The point reached from `u` after `k` steps of `mirrorStep lam`. -/
def actual : Realization family :=
  realize family (fun _ p u => (mirrorStep p.1)^[p.2] u) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (lam : ℝ) (k : ℕ) (u : ℝ), 4 * (-2) ^ k * (u - 1) = u + 2 →
    R.readout () ⟨lam, k⟩ u = 2

/-- With the constant point `0`, the start `u = 2` with `k = 0` satisfies the relation. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := h 0 0 2 (by norm_num)
  norm_num [rejected, realize] at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨0, 1⟩, 1, 3, ?_⟩
  change (mirrorStep 0)^[1] (1 : ℝ) ≠ (mirrorStep 0)^[1] (3 : ℝ)
  norm_num [mirrorStep]

def source : Registration arena (type_of% @iterate_eq_two) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @iterate_eq_two,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@iterate_eq_two) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress.iterate_eq_two.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress.TwoReach.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TwoReach

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
