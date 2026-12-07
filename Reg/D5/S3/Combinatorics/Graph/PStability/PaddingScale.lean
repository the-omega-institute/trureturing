import D5.S3.Combinatorics.Graph.PStability.PaddingScale
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-bound observations for the fixed-label perturbation proofs. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.PStability.PaddingScale

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

open PStablePaddingScale

universe u

abbrev DownParameters := Σ α : Type u, α

abbrev downSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature DownParameters.{u} (fun p => p.1 → ℝ) (fun _ => ℝ)

def downActual : Realization downSignature.{u} :=
  realize downSignature (fun _ p down => down p.2) (fun e => nomatch e)

private def downRejected : Realization downSignature.{u} :=
  realize downSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev downArena : Arena where
  signature := downSignature.{u}
  Law R := ∀ {α : Type u} {length : α → ℕ} {up down mixed : α → ℝ}
    (_ : HalfGraphPadding length up down mixed) (d : ℕ),
    ∃ family : Set α, PStable length down family ∧
      (∀ cutoff : ℕ, ∃ D ∈ family, cutoff ≤ length D) ∧
      ∀ p : Polynomial ℝ, p.natDegree ≤ d →
        ∃ cutoff : ℕ, ∀ D ∈ family, cutoff ≤ length D →
          p.eval (length D : ℝ) < R.readout () ⟨α, D⟩ down

private theorem downRejectedFails (data : ∃ (α : Type u) (length : α → ℕ)
    (up down mixed : α → ℝ), Nonempty (HalfGraphPadding length up down mixed)) :
    ¬ downArena.{u}.Law downRejected.{u} := by
  intro h
  obtain ⟨α, length, up, down, mixed, ⟨input⟩⟩ := data
  obtain ⟨family, _, unbounded, violation⟩ := h input 0
  obtain ⟨cutoff, cutoffLaw⟩ := violation 0 (by simp)
  obtain ⟨D, hD, hlen⟩ := unbounded cutoff
  have hbad := cutoffLaw D hD hlen
  change (0 : Polynomial ℝ).eval (length D : ℝ) < 0 at hbad
  simp at hbad

private def examplePadding : HalfGraphPadding (fun x : ULift.{u} (ℕ × ℕ) => 2 * x.down.1 + x.down.2)
    (fun x => (2 : ℝ) ^ (x.down.1 - 2)) (fun x => (2 : ℝ) ^ (x.down.1 - 2))
    (fun x => (2 : ℝ) ^ (x.down.1 - 2)) where
  sourceRatio m := (2 : ℝ) ^ (m - 2)
  pad m t := ULift.up (m, t)
  length_pad _ _ _ := rfl
  up_pad _ _ _ := rfl
  halfGraph_lower _ _ := le_rfl
  appendix m hm t := by
    let n : ℝ := ↑(2 * m + t : ℕ)
    let r : ℝ := 2 ^ (m - 2)
    have hn : 1 ≤ n := by
      dsimp [n]
      exact_mod_cast (show 1 ≤ 2 * m + t by omega)
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hs : 1 ≤ n ^ 2 := by nlinarith
    have hq : 1 ≤ n ^ 4 + n ^ 2 := hs.trans (le_add_of_nonneg_left (by positivity))
    change AppendixBounds n r r r
    refine ⟨hr, hr, ?_, ?_⟩
    · rw [max_self]
      calc
        r ≤ r + 1 := by linarith
        _ = 1 * (r + 1) := (one_mul _).symm
        _ ≤ n ^ 2 * (r + 1) := mul_le_mul_of_nonneg_right hs (by positivity)
    · rw [min_self]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hq hr

private theorem rejectedFails : ¬ downArena.{u}.Law downRejected.{u} :=
  downRejectedFails ⟨_, _, _, _, _, ⟨examplePadding⟩⟩

def downFamily : Registration downArena.{u} (type_of% @stable_family_above_degree.{u}) where
  actual := downActual
  bridge := Iff.rfl
  variation := ⟨@stable_family_above_degree.{u}, downRejected, rejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    downArena.Law downActual downRejected rejectedFails
  dependence := by
    intro role
    refine ⟨⟨ULift.{u} Unit, ULift.up ()⟩, fun _ => 0, fun _ => 1, ?_⟩
    exact zero_ne_one

def downRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@stable_family_above_degree.{u}) (Realization downSignature.{u}) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.PaddingScale "stable_family_above_degree")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.PaddingScale.downFamily
  realizationSource := none
  generated := false
  arena := .source ⟨downArena.{u}⟩
  objectArena := .source ⟨downArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source downArena.{u} ⟨downFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize downSignature.{u}
    (fun _ p down => down p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.PaddingScale
    definition := none
    coordinates := #[0, 11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "arg", "arg", "body", "body", "arg", "body", "body",
        "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev boundSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Type u) (fun α => α → ℝ) (fun α => α → ℝ)

def boundActual : Realization boundSignature.{u} :=
  realize boundSignature (fun _ _ down => down) (fun e => nomatch e)

private def boundedDown : Realization boundSignature.{u} :=
  realize boundSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

abbrev boundArena : Arena where
  signature := boundSignature.{u}
  Law R := ∀ {α : Type u} {length : α → ℕ} {up down mixed : α → ℝ}
    (_ : HalfGraphPadding length up down mixed),
    ¬ UniversalBound length (R.readout () α down)

private theorem zeroUniversallyBounded {α : Type u} (length : α → ℕ) :
    UniversalBound length (fun _ => 0) := by
  refine ⟨0, fun family _ => ?_⟩
  have hempty : {D | D ∈ family ∧ (0 : Polynomial ℝ).eval (length D : ℝ) < 0} = ∅ := by
    ext D
    simp
  rw [hempty]
  exact Set.finite_empty

private theorem boundedDownFails : ¬ boundArena.{u}.Law boundedDown.{u} :=
  fun h => h examplePadding (zeroUniversallyBounded _)

def boundFamily : Registration boundArena.{u} (type_of% @no_universal_polynomial.{u}) where
  actual := boundActual
  bridge := Iff.rfl
  variation := ⟨@no_universal_polynomial.{u}, boundedDown, boundedDownFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    boundArena.Law boundActual boundedDown boundedDownFails
  dependence := by
    intro role
    refine ⟨ULift.{u} Unit, fun _ => 0, fun _ => 1, ?_⟩
    intro h
    exact zero_ne_one (congrFun h (ULift.up ()))

def boundRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@no_universal_polynomial.{u}) (Realization boundSignature.{u}) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.PaddingScale "no_universal_polynomial")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.PaddingScale.boundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundArena.{u}⟩
  objectArena := .source ⟨boundArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundArena.{u} ⟨boundFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize boundSignature.{u} (fun _ _ down => down) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.PaddingScale
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.PStability.PaddingScale
