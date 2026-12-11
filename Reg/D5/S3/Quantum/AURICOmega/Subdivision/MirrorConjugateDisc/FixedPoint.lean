import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.Common

/-! Source-realized audit of the fixed-point identity of the mirror conjugate disc module: the fixed
point `2 / (1 - τ)` of `h s = τ * s + 2` as a function of `τ`. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

/-! ### `iter_sub_fix`: the fixed point -/

namespace FixedPoint

/-- No parameter. State: the multiplier `τ`. Observation: the fixed point of `h`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℂ) (fun _ => ℂ)

/-- The fixed point `2 / (1 - τ)`. -/
def actual : Realization family :=
  realize family (fun _ _ τ => 2 / (1 - τ)) (fun e => nomatch e)

/-- The constant point `0`. -/
private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (τ c0 : ℂ), τ ≠ 1 → ∀ (k : ℕ),
    (fun s : ℂ => τ * s + 2)^[k] c0 - 2 / (1 - τ) = τ ^ k * (c0 - R.readout () () τ)

/-- With the constant point `0`, the identity at `τ = 0`, `c0 = 0` and `k = 0` would read
`-2 = 0`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := h 0 0 zero_ne_one 0
  norm_num [rejected, realize] at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 2, ?_⟩
  change (2 : ℂ) / (1 - 0) ≠ 2 / (1 - 2)
  norm_num

def source : Registration arena (type_of% @iter_sub_fix) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @iter_sub_fix,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@iter_sub_fix) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.iter_sub_fix.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.FixedPoint.source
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
      path := #["body", "body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FixedPoint

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
