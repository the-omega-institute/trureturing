import D5.S3.Geometry.Polygons.MehrdadEvenRadiusZonotope
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! The integer coordinate readout in the real representation. -/

namespace Reg.D5.S3.Geometry.Polygons.MehrdadEvenRadiusZonotope

open _root_.D5.S3.Geometry.Polygons.MehrdadEvenRadiusZonotope
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

noncomputable section

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℤ) (fun _ => ℝ)

def readout (_ : Unit) (_ : Unit) (x : ℤ) : ℝ := x

def actual : Realization signature :=
  realize signature readout (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1000000) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (m n : ℕ), 7 ≤ m → 0 < n → Even n →
    let Grid := Fin m → Fin (2 * n + 1)
    let coordinate (a : Grid) (i : Fin m) : ℤ := ((a i).val : ℤ) - (n : ℤ)
    let norm (a : Grid) : ℕ := Finset.univ.sup (fun i : Fin m => (coordinate a i).natAbs)
    let directions : Finset Grid := by
      classical
      exact Finset.univ.filter fun a =>
        (∃ i : Fin m, 0 < coordinate a i ∧
          ∀ j : Fin m, j < i → coordinate a j = 0) ∧
        (∀ q : ℕ, 2 ≤ q → ∃ i : Fin m, ¬ ((q : ℤ) ∣ coordinate a i))
    let multiplicity (a : Grid) : ℕ := n / norm a
    ∃ p : Fin m → ℤ,
      (∃ t : Grid → ℝ,
        (∀ a ∈ directions, 0 ≤ t a ∧ t a ≤ (multiplicity a : ℝ)) ∧
        (∀ i : Fin m, R.readout () () (p i) = ∑ a ∈ directions, t a * (coordinate a i : ℝ))) ∧
      ¬ ∃ c : Grid → ℤ,
        (∀ a ∈ directions, 0 ≤ c a ∧ c a ≤ (multiplicity a : ℤ)) ∧
        (∀ i : Fin m, p i = ∑ a ∈ directions, c a * coordinate a i)

private theorem bridge : (type_of% @counterexample) ↔ arena.Law actual := Iff.rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  classical
  intro h
  obtain ⟨_, ⟨t, ht, hp⟩, _⟩ := h 7 2 (by decide) (by decide) ⟨1, by decide⟩
  have hfirst := hp 0
  change (1000000 : ℝ) = _ at hfirst
  have sumBound (s : Finset (Fin 7 → Fin 5))
      (hs : ∀ a ∈ s, 0 ≤ t a ∧
        t a ≤ ((2 / Finset.univ.sup (fun i : Fin 7 => (((a i).val : ℤ) - 2).natAbs) : ℕ) : ℝ)) :
      (∑ a ∈ s, t a * ((((a 0).val : ℤ) - 2 : ℤ) : ℝ)) ≤ 312500 := by
    have step (a : Fin 7 → Fin 5) (ha : a ∈ s) :
        t a * ((((a 0).val : ℤ) - 2 : ℤ) : ℝ) ≤ (4 : ℝ) := by
      have hb := hs a ha
      have ht' : t a ≤ 2 := hb.2.trans (by exact_mod_cast (Nat.div_le_self 2 _))
      have ha0 : ((a 0).val : ℝ) ≤ 4 := by exact_mod_cast (show (a 0).val ≤ 4 by omega)
      push_cast
      calc
        _ ≤ t a * 2 := mul_le_mul_of_nonneg_left (by linarith) hb.1
        _ ≤ 4 := by linarith
    have hle := Finset.sum_le_sum step
    simp only [Finset.sum_const, nsmul_eq_mul] at hle
    have hc : s.card ≤ 78125 := (Finset.card_le_univ s).trans (by simp)
    have hcr : (s.card : ℝ) ≤ 78125 := by exact_mod_cast hc
    linarith
  have hle := sumBound _ ht
  have he : (1000000 : ℝ) ≤ 312500 := hfirst.le.trans hle
  norm_num at he

private theorem observes : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  norm_num [actual, realize, readout]

def evidence : Registration arena (type_of% @counterexample) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp counterexample, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := observes

def registration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@counterexample) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Polygons.MehrdadEvenRadiusZonotope.unit
  realizationName := `Reg.D5.S3.Geometry.Polygons.MehrdadEvenRadiusZonotope.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature readout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Polygons.MehrdadEvenRadiusZonotope
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "fn", "arg", "arg", "body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Polygons.MehrdadEvenRadiusZonotope
