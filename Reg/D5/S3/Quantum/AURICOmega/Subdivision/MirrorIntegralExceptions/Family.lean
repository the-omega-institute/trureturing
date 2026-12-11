import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.Mechanism

/-! Source-realized audits of the integer family of the integral exceptions module: the value
`mu (q r) (p / q) j`, the integer `bSeq p q r N` in the growth bound and in the rational start
of the main theorem, and the value of `M` at the multiplier in the failure of the
classification. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

/-- Parameters: the integers `p q r`. State: the index. Observation: `bSeq p q r` there. -/
abbrev bFamily : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℤ, Σ _ : ℤ, ℤ) (fun _ => ℕ) (fun _ => ℤ)

theorem bDependence (actual : Realization bFamily)
    (h : ∀ N, actual.readout () ⟨1, 1, 1⟩ N = bSeq 1 1 1 N) :
    ObservationalDependence bFamily actual := by
  intro _
  refine ⟨⟨1, 1, 1⟩, 0, 1, ?_⟩
  rw [h, h]
  norm_num [bSeq]

/-! ### `mu_bridge`: the value `mu (q r) (p / q) j` -/

namespace Bridge

/-- Parameters: the integers `p q r`. State: the index `j`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℤ, Σ _ : ℤ, ℤ) (fun _ => ℕ) (fun _ => ℝ)

/-- The value `mu (q r) (p / q) j` over the reals. -/
def actual : Realization family :=
  realize family (fun _ p j => mu ((p.2.1 : ℝ) * p.2.2) ((p.1 : ℝ) / p.2.1) j)
    (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {p q r : ℤ}, q ≠ 0 → ∀ (j : ℕ),
    R.readout () ⟨p, q, r⟩ j = (r : ℝ) * (bSeq p q r j : ℝ)

/-- With the constant value `0`, `p = q = r = 1` and `j = 0` would give `0 = 1`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := h (p := 1) (q := 1) (r := 1) one_ne_zero 0
  norm_num [rejected, realize, bSeq] at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨0, 1, 1⟩, 0, 1, ?_⟩
  change mu (((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)) (((0 : ℤ) : ℝ) / ((1 : ℤ) : ℝ)) 0 ≠
    mu (((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)) (((0 : ℤ) : ℝ) / ((1 : ℤ) : ℝ)) 1
  norm_num [mu]

def source : Registration arena (type_of% @mu_bridge) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @mu_bridge,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mu_bridge) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.mu_bridge.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.Bridge.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Bridge

/-! ### `bSeq_growth`: the integer `bSeq p q r N` in the bound -/

namespace Growth

abbrev family : Signature := bFamily

/-- The integer `bSeq p q r N`. -/
def actual : Realization family :=
  realize family (fun _ p N => bSeq p.1 p.2.1 p.2.2 N) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {p q r : ℤ}, 1 ≤ p → 1 ≤ q → 1 ≤ r → ∀ {N : ℕ}, Even N → 2 ≤ N →
    ¬ (N = 2 ∧ r = 1 ∧ p = 1 ∧ q ≤ 2) → p + (2 * N + 3) * q + 2 ≤ R.readout () ⟨p, q, r⟩ N

/-- With the constant value `0`, `p = q = r = 1` and `N = 4` would give `14 ≤ 0`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := h (p := 1) (q := 1) (r := 1) le_rfl le_rfl le_rfl (N := 4) ⟨2, rfl⟩ (by norm_num)
    (by omega)
  norm_num [rejected, realize] at this

private theorem dependence : ObservationalDependence family actual :=
  bDependence actual (fun _ => rfl)

def source : Registration arena (type_of% @bSeq_growth) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @bSeq_growth,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bSeq_growth) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.bSeq_growth.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.Growth.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Growth

/-! ### `integer_family_main`: the integer `bSeq p q r N` in the rational start -/

namespace Main

abbrev family : Signature := bFamily

/-- The integer `bSeq p q r N`. -/
def actual : Realization family :=
  realize family (fun _ p N => bSeq p.1 p.2.1 p.2.2 N) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (p q r : ℤ), 1 ≤ p → 1 ≤ q → 1 ≤ r → ∀ (N : ℕ), Even N → 2 ≤ N →
    ¬ (N = 2 ∧ r = 1 ∧ p = 1 ∧ q ≤ 2) →
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ IsIntegral ℤ lam ∧ M ((q : ℝ) * r) ((p : ℝ) / q) N lam = 0 ∧
      let x0 : ℚ := 2 + 2 * q * r / (r * R.readout () ⟨p, q, r⟩ N - 1)
      (2 < x0 ∧ x0 < 3) ∧ (mirrorStep lam)^[N + 3] (x0 : ℝ) = (p : ℝ) / q

/-- With the constant value `0`, `p = q = r = 1` and `N = 4` would give the start
`2 + 2 / (0 - 1) = 0`, which is not above `2`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨lam, -, -, -, -, hx⟩ := h 1 1 1 le_rfl le_rfl le_rfl 4 ⟨2, rfl⟩ (by norm_num)
    (by omega)
  have := hx.1.1
  norm_num [rejected, realize] at this

private theorem dependence : ObservationalDependence family actual :=
  bDependence actual (fun _ => rfl)

def source : Registration arena (type_of% @integer_family_main) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @integer_family_main,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integer_family_main) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.integer_family_main.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.Main.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "arg", "arg", "value", "arg", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Main

/-! ### `integer_family_classification_fails`: the value of `M` at the multiplier -/

namespace FamilyFails

/-- Parameters: the integers `p q r` and the degree `N`. State: the point `y`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℤ, Σ _ : ℤ, Σ _ : ℤ, ℕ) (fun _ => ℝ)
    (fun _ => ℝ)

/-- The value `M (q r) (p / q) N y`. -/
def actual : Realization family :=
  realize family (fun _ p y => M ((p.2.1 : ℝ) * p.2.2.1) ((p.1 : ℝ) / p.2.1) p.2.2.2 y)
    (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (p q r : ℤ), 1 ≤ p → 1 ≤ q → 1 ≤ r → ∀ (N : ℕ), Even N → 2 ≤ N →
    ¬ (N = 2 ∧ r = 1 ∧ p = 1 ∧ q ≤ 2) →
    ((p : ℚ) / q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * ((p : ℚ) / q - 1) = (p : ℚ) / q + 2) →
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ IsIntegral ℤ lam ∧ R.readout () ⟨p, q, r, N⟩ lam = 0 ∧
      ¬ ∀ s : ℚ, ((∃ n : ℕ, (mirrorStep lam)^[n] (s : ℝ) = 1 ∨ (mirrorStep lam)^[n] (s : ℝ) = 2) ↔
        (s = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (s - 1) = s + 2))

/-- With the constant value `1`, `p = q = r = 1` and `N = 4` would give `1 = 0`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨lam, -, -, -, h1, -⟩ := h 1 1 1 le_rfl le_rfl le_rfl 4 ⟨2, rfl⟩ (by norm_num)
    (by omega) (Or.inl (by norm_num))
  norm_num [rejected, realize] at h1

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨0, 1, 1, 1⟩, 0, 1, ?_⟩
  change M (((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)) (((0 : ℤ) : ℝ) / ((1 : ℤ) : ℝ)) 1 0 ≠
    M (((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)) (((0 : ℤ) : ℝ) / ((1 : ℤ) : ℝ)) 1 1
  norm_num [M, mu]

def source : Registration arena (type_of% @integer_family_classification_fails) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @integer_family_classification_fails,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integer_family_classification_fails) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.integer_family_classification_fails.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions.FamilyFails.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions
    definition := none
    coordinates := #[0, 1, 2, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FamilyFails

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions
