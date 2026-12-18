import D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscTail
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.Common

/-! Source-realized audits of the one-disc tail module. The finite tail certificate reads `‖τ‖` in
the conjunct `‖τ‖ < 1` of its right side, and the constant reading `0` fails at `τ = 2`, which
satisfies the one-disc condition and has no certificate, since the fixed point `2 / (1 - 2) = -2`
has negative real part; the eventual-layers criterion reads `Re τ` in the real-axis disjunct, and
the constant reading `0` fails at `τ = 1`, where every layer holds and `‖τ‖ < 1` fails. That
`τ = -1` and `τ = i` have no tail of layers is compiled as examples. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscTail
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscTail
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

/-- `OneDisc 1`: the real point `1` is `-(-1)` with `-1 < 1`. -/
private theorem oneDisc_one : OneDisc (1 : ℂ) := by
  have := (oneDisc_neg_real_iff (-1)).mpr (by norm_num)
  simpa using this

/-! ### `exists_tail_iff`: the norm in the conjunct `‖τ‖ < 1` -/

namespace Tail

/-- No parameter. State: the point `τ`. Observation: its norm. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

/-- The norm `‖τ‖`. -/
def actual : Realization family :=
  realize family (fun _ _ τ => ‖τ‖) (fun e => nomatch e)

/-- The constant `0`, which drops the conjunct `‖τ‖ < 1` from the right side. -/
private def rejected : Realization family :=
  realize family (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law X := ∀ (τ : ℂ),
    (∃ K : ℕ, (∀ k : ℕ, 1 ≤ k → k < K → ‖τ‖ ^ k < ((fun s : ℂ => τ * s + 2)^[k] 1).re) ∧
        ‖τ‖ ^ K * (1 + ‖1 - 2 / (1 - τ)‖) < (2 / (1 - τ)).re) ↔
      X.readout () () τ < 1 ∧ OneDisc τ

/-- At `τ = 2`: `OneDisc 2` holds, and the fixed point is `2 / (1 - 2) = -2`, so the tail
inequality would bound a nonnegative number by `-2`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨K, -, ht⟩ :=
    (h 2).2 ⟨by simp only [rejected, realize]; exact zero_lt_one,
      Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.oneDisc_two⟩
  have hp : (2 : ℂ) / (1 - 2) = -2 := by norm_num
  rw [hp, show ((-2 : ℂ)).re = -2 by simp] at ht
  have : (0 : ℝ) ≤ ‖(2 : ℂ)‖ ^ K * (1 + ‖1 - (-2 : ℂ)‖) := by positivity
  linarith

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change ‖(0 : ℂ)‖ ≠ ‖(1 : ℂ)‖
  simp

def source : Registration arena (type_of% @exists_tail_iff) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @exists_tail_iff,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_tail_iff) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscTail.exists_tail_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscTail.Tail.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscTail
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Tail

/-! ### `tail_layers_iff`: the real part in the real-axis disjunct -/

namespace Layers

/-- No parameter. State: the point `τ`. Observation: its real part. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

/-- The real part `τ.re`. -/
def actual : Realization family :=
  realize family (fun _ _ τ => τ.re) (fun e => nomatch e)

/-- The constant `0`, which drops the real-axis disjunct. -/
private def rejected : Realization family :=
  realize family (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law X := ∀ (τ : ℂ),
    (∃ N : ℕ, ∀ k : ℕ, N ≤ k → ‖τ‖ ^ k < ((fun s : ℂ => τ * s + 2)^[k] 1).re) ↔
      ‖τ‖ < 1 ∨ (τ.im = 0 ∧ 1 ≤ X.readout () () τ)

/-- At `τ = 1`: every layer holds (`OneDisc 1`), while `‖1‖ < 1` and `1 ≤ 0` fail. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  rcases (h 1).1 ⟨1, fun k hk => oneDisc_one k hk⟩ with h1 | ⟨-, h0⟩
  · simp at h1
  · simp only [rejected, realize] at h0
    norm_num at h0

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), (0 : ℂ), (1 : ℂ), ?_⟩
  change (0 : ℂ).re ≠ (1 : ℂ).re
  norm_num

def source : Registration arena (type_of% @tail_layers_iff) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @tail_layers_iff,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tail_layers_iff) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscTail.tail_layers_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscTail.Layers.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscTail
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Layers

/-! ### Points without a tail of layers -/

/-- `τ = -1`: no tail of layers, although `‖τ‖ ≤ 1`. -/
example : ¬ ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    ‖(-1 : ℂ)‖ ^ k < ((fun s : ℂ => (-1 : ℂ) * s + 2)^[k] 1).re := by
  rw [tail_layers_iff]; norm_num

/-- `τ = i`: no tail of layers, although `‖τ‖ ≤ 1`. -/
example : ¬ ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    ‖Complex.I‖ ^ k < ((fun s : ℂ => Complex.I * s + 2)^[k] 1).re := by
  rw [tail_layers_iff]; simp

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscTail

end
