import Reg.D5.S1.FixedPoints.CyclicFiniteChains
import D5.S1.FixedPoints.OddCyclicFiniteChainsSharpness
import Batteries.Tactic.OpenPrivate

/-! Source-bound observations for odd-sign synchronous cyclic rank dynamics. -/

namespace Reg.D5.S1.FixedPoints.OddCyclicFiniteChainsSharpness

open LeanInformationAudit Function
open Fin.NatCast
open _root_.D5.S1.FixedPoints.CyclicFiniteChains hiding synchronous_sharpness
open _root_.D5.S1.FixedPoints.OddCyclicFiniteChains
open _root_.D5.S1.FixedPoints.OddCyclicFiniteChainsSharpness
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open private tick_identity zero_not_periodic_one from Reg.D5.S1.FixedPoints.CyclicFiniteChains

noncomputable section

private abbrev Ranks (k : ℕ) := Fin k → ℕ
private abbrev Edges (k : ℕ) := Fin k → ℕ → ℕ

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun k => Edges k) (fun k => Set (Ranks k))

def actual : Realization signature :=
  realize signature (fun _ _ f => periodicPts (tick f)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} [NeZero k] (n : Ranks k),
    ∃ (m L : ℕ) (start : Fin k),
      (∀ i, m ≤ n i) ∧
      (∀ i, ∃ j, n j = m ∧ distance i j ≤ L) ∧
      L < k ∧ (∀ d < L, m < n (start + (d : Fin k))) ∧
      n (start + (L : Fin k)) = m ∧
      ∀ r : ℕ, 0 < r → r ≤ m →
        ∃ (f : Edges k) (x : Ranks k),
          SingleSeam f (start - 1) ∧
          (∀ i a, a < n i → f i a < n (i + 1)) ∧ Valid n x ∧
          (periodicRanks n f (start - 1)).card = r ∧
          (tick f)^[k * (m - r) + L] x ∈ R.readout () k f ∧
          ∀ t < k * (m - r) + L, (tick f)^[t] x ∉ periodicPts (tick f)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨m, L, start, _, _, _, _, hmin, witness⟩ := @h 1 inferInstance (fun _ => 1)
  have hm : m = 1 := hmin.symm
  obtain ⟨f, x, _, _, _, _, bad, _⟩ := witness 1 Nat.one_pos (by omega)
  exact bad

def family : Registration arena (type_of% @synchronous_sharpness) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@synchronous_sharpness, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨1, (fun _ => id), (fun _ _ => 0), ?_⟩
    intro h
    change periodicPts (tick (fun _ : Fin 1 => id)) =
      periodicPts (tick (fun _ _ => 0)) at h
    apply zero_not_periodic_one
    rw [← h, tick_identity]
    exact mk_mem_periodicPts Nat.one_pos (by rfl)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@synchronous_sharpness) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.FixedPoints.OddCyclicFiniteChainsSharpness.synchronous_sharpness.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.OddCyclicFiniteChainsSharpness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.FixedPoints.OddCyclicFiniteChainsSharpness
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "arg", "body", "body", "body", "arg",
        "body", "arg", "body", "arg", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end
end Reg.D5.S1.FixedPoints.OddCyclicFiniteChainsSharpness
