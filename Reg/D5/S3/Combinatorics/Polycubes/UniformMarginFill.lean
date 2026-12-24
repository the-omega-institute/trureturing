import D5.S3.Combinatorics.Polycubes.UniformMarginFill
import Reg.D5.S3.Combinatorics.Polycubes.OrderedFillProbe

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open _root_.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open _root_.D5.S3.Combinatorics.Polycubes.UniformMarginFill
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Combinatorics.Polycubes.UniformMarginFill

noncomputable section

private abbrev signature := OrderedFillProbe.probeArena.signature

private def zeroDistance : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev profileArena : Arena where
  signature := signature
  Law T :=
    ∀ {d k : ℕ} {left right : Fin d → ℕ} (e : Fin k ≃ Axis left right)
      (D : ℕ) (g : ℤ) (_ : ∀ i, marginGap left right (e i) = g)
      (hA : (signFamily left right D).Nonempty) (_ : (bilateralAxes left right).card ≤ D),
      let B := thresholdSigns (marginGap left right ∘ e) (2*(D : ℤ)-baseCapacity left right)
      ∃ s ∈ B, (∀ u ∈ B, positiveCount s ≤ positiveCount u) ∧
        let q := positiveCount s
        let c : ℤ := 2*(q : ℤ)-k
        (∀ r : ℕ, gridLevel (signFamily left right D) hA r =
          if 0 ≤ c then c*r else c*(r%2 : ℕ)) ∧
        (∀ r n : ℕ, AttainableBy left right (r+1) D n ↔
          leastTick (T.readout () () D) k q r ≤ n) ∧
        ∀ shift onset gain : ℕ,
          (∀ r ≥ onset, leastTick D k q (r+shift) = leastTick D k q r + gain) ↔
            if k ≤ 2*q then gain = (D-k+q)*shift else
              shift%2 = 0 ∧ gain = (2*D-k)*(shift/2)

private theorem zero_rejected : ¬ profileArena.Law zeroDistance := by
  classical
  intro law
  let L : Fin 1 → ℕ := fun _ => 0
  let R : Fin 1 → ℕ := fun _ => 1
  have haxes : bilateralAxes L R = ∅ := by ext i; simp [bilateralAxes, L]
  let : IsEmpty (Axis L R) := ⟨fun i => by simpa [haxes] using i.property⟩
  let e : Fin 0 ≃ Axis L R := Equiv.equivOfIsEmpty _ _
  let σ : Fin 1 → Bool := fun _ => true
  have hf : feasible L R 1 σ := by simp [feasible, orientedCapacity, haxes, L, R]
  have hA : (signFamily L R 1).Nonempty :=
    ⟨reversedSign L R σ, mem_signFamily.mpr ⟨σ, hf, rfl⟩⟩
  have hk : (bilateralAxes L R).card ≤ 1 := by simp [haxes]
  obtain ⟨s, _, _, hscore, htick, _⟩ := law e 1 0 (fun i => Fin.elim0 i) hA hk
  have htry : AttainableBy L R 1 1 0 := (htick 0 0).mpr (by
    change leastTick 0 0 (positiveCount s) 0 ≤ 0
    simp [leastTick])
  have hzero : gridLevel (signFamily L R 1) hA 0 = 0 := by
    simpa using hscore 0
  have ht := (exact_timing_inequality L R 1 0 0 hk hA).mp htry
  norm_num [hzero] at ht

def profileFamily : Registration profileArena (type_of% @uniform_margin_profile) where
  actual := OrderedFillProbe.probeFamily.actual
  bridge := Iff.rfl
  variation := ⟨@uniform_margin_profile, zeroDistance, zero_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ zero_rejected
  dependence := OrderedFillProbe.probeFamily.dependence

def profileRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@uniform_margin_profile) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.UniformMarginFill.uniform_margin_profile.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.UniformMarginFill.profileFamily
  realizationSource := none
  generated := false
  arena := .source ⟨profileArena⟩
  objectArena := .source ⟨profileArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source profileArena ⟨profileFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ D => D) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.UniformMarginFill
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg",
        "arg", "body", "body", "arg", "fn", "arg", "body", "body", "arg", "fn", "arg", "fn", "fn", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Polycubes.UniformMarginFill
