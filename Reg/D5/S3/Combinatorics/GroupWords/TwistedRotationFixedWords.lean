import D5.S3.Combinatorics.GroupWords.TwistedRotationFixedWords
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observation of the power `m` in the exponent `gcd m N` of the number of
words fixed by the `m`-th power of a twisted rotation. -/

namespace Reg.D5.S3.Combinatorics.GroupWords.TwistedRotationFixedWords

open _root_.D5.S3.Combinatorics.GroupWords.TwistedRotationFixedWords
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Finset
open LeanInformationAudit

noncomputable section

universe u

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ m => m) (fun e => nomatch e)

private def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (0 : ℕ), (1 : ℕ), ?_⟩
  change (0 : ℕ) ≠ 1
  decide

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {A : Type u} {N : ℕ} [Fintype A] [DecidableEq A] [NeZero N] (τ : ZMod N → A → A),
    (∀ m : ℕ, #{X | (twistedRotation τ)^[m] X = X} =
      #{a | (loop τ)^[m / Nat.gcd m N] a = a} ^ Nat.gcd (R.readout () () m) N) ∧
    (∀ m : ℕ, #{X | (twistedRotation fun (_ : ZMod N) (a : A) => a)^[m] X = X} =
      Fintype.card A ^ Nat.gcd m N) ∧
    [∀ m : ℕ, #{X | (twistedRotation τ)^[m] X = X} =
        #{X | (twistedRotation fun (_ : ZMod N) (a : A) => a)^[m] X = X},
      #{X | twistedRotation τ X = X} =
        #{X | twistedRotation (fun (_ : ZMod N) (a : A) => a) X = X},
      loop τ = id].TFAE

/-- For two slots, the identity on two letters and the first power, the exponent is `1` and not `2`. -/
private theorem rejected : ¬ arena.{u}.Law constant := by
  intro law
  have h := (law (A := ULift.{u} (Fin 2)) (N := 2) (fun _ a => a)).1 1
  rw [(card_fixed_twistedRotation (A := ULift.{u} (Fin 2)) (N := 2) (fun _ a => a)).2.1 1] at h
  change Fintype.card (ULift.{u} (Fin 2)) ^ Nat.gcd 1 2 = _ ^ Nat.gcd 0 2 at h
  norm_num at h
  generalize Finset.card _ = c at h
  rcases Nat.lt_or_ge c 2 with hc | hc
  · rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp at h
  · have := Nat.pow_le_pow_left hc 2
    omega

def family : Registration arena.{u} (type_of% @card_fixed_twistedRotation.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_fixed_twistedRotation, constant, rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected
  dependence := depends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_fixed_twistedRotation.{u}) (Realization signature) Unit Unit where
  unitName := .str ``card_fixed_twistedRotation "audit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ m => m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupWords.TwistedRotationFixedWords
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "arg", "arg",
        "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.GroupWords.TwistedRotationFixedWords
