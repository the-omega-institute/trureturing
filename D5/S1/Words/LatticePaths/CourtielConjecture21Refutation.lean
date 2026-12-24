/- GID: D5/S1/Words/LatticePaths/CourtielConjecture21Refutation
   generality: I
   mirror-B: D5/B/S1/Words/LatticePaths/CourtielConjecture21Refutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Data.List.OfFn]
   utility: kind=certified-instance; basis=refutes=gid:D5/S1/Words/LatticePaths/CourtielConjecture21Refutation.claim; result=D5/S1/Words/LatticePaths/CourtielConjecture21Refutation.result; claim=D5/S1/Words/LatticePaths/CourtielConjecture21Refutation.claim
   digest: Five steps in the three-dimensional orthant refute Courtiel–Melczer–Mishna–Raschel's Conjecture 21. -/

/-
Admission basis: open-problem-resolution, issue #44012.
Proof shape for result: content. The proof uses induction on legal origin
walks to establish the axis invariant and the unit weight at every length.
The two legal interior loops provide the centrality contradiction.
The support theorems are private and used by the refutation.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Courtiel–Melczer–Mishna–Raschel, Conjecture 21

The walk model follows Definition 12 and Equations (34)–(36) of
*Weighted Lattice Walks and Universality Classes*, arXiv:1609.05839v2.
Equality of formal series is expressed by equality at every coefficient index.
-/

namespace D5.S1.Words.LatticePaths.CourtielConjecture21Refutation

open scoped BigOperators

abbrev Point (d : ℕ) := Fin d → ℤ
abbrev Step {d : ℕ} (S : Finset (Point d)) := {s : Point d // s ∈ S}

variable {d : ℕ} {S : Finset (Point d)}

def InOrthant (point : Point d) : Prop :=
  ∀ i, 0 ≤ point i

/-- The initial vertex and all successive vertices, including the endpoint. -/
def vertices (start : Point d) (word : List (Step S)) : List (Point d) :=
  word.scanl (fun point step => point + step.val) start

def Legal (start : Point d) (word : List (Step S)) : Prop :=
  ∀ point ∈ vertices start word, InOrthant point

@[simp] private theorem legal_nil (start : Point d) :
    Legal (S := S) start [] ↔ InOrthant start := by
  simp [Legal, vertices]

@[simp] private theorem legal_cons (start : Point d) (step : Step S) (word : List (Step S)) :
    Legal start (step :: word) ↔ InOrthant start ∧ Legal (start + step.val) word := by
  simp only [Legal, vertices, List.scanl_cons, List.forall_mem_cons]

private theorem legal_start (start : Point d) (word : List (Step S)) (h : Legal start word) :
    InOrthant start := by
  cases word with
  | nil => exact (legal_nil start).mp h
  | cons step word => exact ((legal_cons start step word).mp h).1

def endpoint (start : Point d) (word : List (Step S)) : Point d :=
  word.foldl (fun point step => point + step.val) start

def walkWeight (weight : Step S → ℝ) (word : List (Step S)) : ℝ :=
  (word.map weight).prod

private theorem unit_walkWeight (word : List (Step S)) :
    walkWeight (fun _ => 1) word = 1 := by
  induction word with
  | nil => rfl
  | cons step word ih =>
    change (1 : ℝ) * walkWeight (fun _ => 1) word = 1
    rw [one_mul, ih]

noncomputable def coefficient (weight : Step S → ℝ) (exponent : Fin d → ℕ) (n : ℕ) : ℝ := by
  classical
  exact ∑ f : Fin n → Step S,
    let word := List.ofFn f
    if Legal 0 word ∧ endpoint 0 word = (fun i => (exponent i : ℤ))
    then walkWeight weight word else 0

def ScalesSeries (weight : Step S → ℝ) (α : Fin d → ℝ) (β : ℝ) : Prop :=
  ∀ (exponent : Fin d → ℕ) (n : ℕ),
    coefficient weight exponent n =
      (∏ i, α i ^ exponent i) * β ^ n * coefficient (S := S) (fun _ => 1) exponent n

/-- The common starting point is arbitrary. Both words stay in the orthant. -/
def Central (weight : Step S → ℝ) : Prop :=
  ∀ (start : Point d) (first second : List (Step S)),
    Legal start first → Legal start second →
    first.length = second.length → endpoint start first = endpoint start second →
    walkWeight weight first = walkWeight weight second

def StepFormula (weight : Step S → ℝ) (α : Fin d → ℝ) (β : ℝ) : Prop :=
  ∀ step : Step S, weight step = β * ∏ i, α i ^ step.val i

/-- The consequent uses the same scaling constants as the coefficient identity. -/
def claim : Prop :=
  ∀ (d : ℕ) (S : Finset (Point d)) (weight : Step S → ℝ),
    (∀ step, 0 < weight step) →
    ∀ (α : Fin d → ℝ) (β : ℝ), ScalesSeries weight α β →
      Central weight ∧ StepFormula weight α β

private def east : Point 3 := ![1, 0, 0]
private def west : Point 3 := ![-1, 0, 0]
private def stepA : Point 3 := ![0, -1, 2]
private def stepB : Point 3 := ![0, 2, -1]
private def stepC : Point 3 := ![0, -1, -1]

private def witnessSteps : Finset (Point 3) := {east, west, stepA, stepB, stepC}

private theorem witness_step_cases (s : Step witnessSteps) :
    s.val = east ∨ s.val = west ∨ s.val = stepA ∨ s.val = stepB ∨ s.val = stepC := by
  simpa only [witnessSteps, Finset.mem_insert, Finset.mem_singleton] using s.property

private def letterE : Step witnessSteps := ⟨east, by simp [witnessSteps]⟩
private def letterW : Step witnessSteps := ⟨west, by simp [witnessSteps]⟩
private def letterA : Step witnessSteps := ⟨stepA, by simp [witnessSteps]⟩
private def letterB : Step witnessSteps := ⟨stepB, by simp [witnessSteps]⟩
private def letterC : Step witnessSteps := ⟨stepC, by simp [witnessSteps]⟩

/-- The step with third coordinate 2 is `stepA`. -/
private noncomputable def witnessWeight (step : Step witnessSteps) : ℝ :=
  if step.val 2 = 2 then 2 else 1

private theorem witness_positive (step : Step witnessSteps) : 0 < witnessWeight step := by
  unfold witnessWeight
  split <;> norm_num

private def OnAxis (point : Point 3) : Prop :=
  point 1 = 0 ∧ point 2 = 0

private theorem axial_step {start : Point 3} (haxis : OnAxis start)
    (s : Step witnessSteps) (hnext : InOrthant (start + s.val)) : OnAxis s.val := by
  rcases witness_step_cases s with hs | hs | hs | hs | hs
  · rw [hs]
    exact ⟨rfl, rfl⟩
  · rw [hs]
    exact ⟨rfl, rfl⟩
  · have hy := hnext (1 : Fin 3)
    rw [Pi.add_apply, haxis.1, hs] at hy
    change (0 : ℤ) ≤ 0 + (-1) at hy
    norm_num at hy
  · have hz := hnext (2 : Fin 3)
    rw [Pi.add_apply, haxis.2, hs] at hz
    change (0 : ℤ) ≤ 0 + (-1) at hz
    norm_num at hz
  · have hy := hnext (1 : Fin 3)
    rw [Pi.add_apply, haxis.1, hs] at hy
    change (0 : ℤ) ≤ 0 + (-1) at hy
    norm_num at hy

private theorem axis_walk (word : List (Step witnessSteps)) (start : Point 3)
    (haxis : OnAxis start) (hlegal : Legal start word) :
    (∀ point ∈ vertices start word, OnAxis point) ∧ walkWeight witnessWeight word = 1 := by
  induction word generalizing start with
  | nil =>
    exact ⟨by simpa [vertices] using haxis, rfl⟩
  | cons step word ih =>
    have tailLegal := ((legal_cons start step word).mp hlegal).2
    have stepAxial := axial_step haxis step (legal_start (start + step.val) word tailLegal)
    have nextAxial : OnAxis (start + step.val) := by
      exact ⟨by simp only [Pi.add_apply, haxis.1, stepAxial.1, add_zero],
        by simp only [Pi.add_apply, haxis.2, stepAxial.2, add_zero]⟩
    obtain ⟨tailAxial, tailWeight⟩ := ih (start + step.val) nextAxial tailLegal
    constructor
    · simpa only [vertices, List.scanl_cons, List.forall_mem_cons] using
        (show OnAxis start ∧ ∀ point ∈ vertices (start + step.val) word, OnAxis point
          from ⟨haxis, tailAxial⟩)
    · have stepWeight : witnessWeight step = 1 := by simp [witnessWeight, stepAxial.2]
      change witnessWeight step * walkWeight witnessWeight word = 1
      rw [stepWeight, one_mul, tailWeight]

private theorem origin_walk_axis_and_weight (word : List (Step witnessSteps)) (h : Legal 0 word) :
    (∀ point ∈ vertices 0 word, OnAxis point) ∧ walkWeight witnessWeight word = 1 :=
  axis_walk word 0 ⟨rfl, rfl⟩ h

private theorem witness_coefficients (exponent : Fin 3 → ℕ) (n : ℕ) :
    coefficient witnessWeight exponent n =
      coefficient (S := witnessSteps) (fun _ => 1) exponent n := by
  classical
  unfold coefficient
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : Legal 0 (List.ofFn f) ∧ endpoint 0 (List.ofFn f) = (fun i => (exponent i : ℤ))
  · simp only [ite_eq_left h, (origin_walk_axis_and_weight (List.ofFn f) h.1).2, unit_walkWeight]
  · simp only [ite_eq_right h]

private theorem witness_unit_scalings : ScalesSeries witnessWeight (fun _ => 1) 1 := by
  intro exponent n
  simpa only [one_pow, Finset.prod_const_one, one_mul] using witness_coefficients exponent n

private def interiorStart : Point 3 := ![1, 2, 2]
private def transverseLoop : List (Step witnessSteps) :=
  [letterA, letterB, letterC, letterA, letterB, letterC]
private def axialLoop : List (Step witnessSteps) :=
  [letterE, letterE, letterE, letterW, letterW, letterW]

private theorem orthant_three (point : Point 3) :
    InOrthant point ↔ 0 ≤ point 0 ∧ 0 ≤ point 1 ∧ 0 ≤ point 2 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨hx, hy, hz⟩ i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz

private theorem transverse_legal : Legal interiorStart transverseLoop := by
  simp only [transverseLoop, legal_cons, legal_nil, orthant_three]
  decide

private theorem axial_legal : Legal interiorStart axialLoop := by
  simp only [axialLoop, legal_cons, legal_nil, orthant_three]
  decide

private theorem transverse_returns : endpoint interiorStart transverseLoop = interiorStart := by
  funext i
  fin_cases i <;> decide

private theorem axial_returns : endpoint interiorStart axialLoop = interiorStart := by
  funext i
  fin_cases i <;> decide

private theorem transverse_weight : walkWeight witnessWeight transverseLoop = 4 := by
  have ha : witnessWeight letterA = 2 := ite_eq_left rfl
  have hb : witnessWeight letterB = 1 := ite_eq_right (by decide)
  have hc : witnessWeight letterC = 1 := ite_eq_right (by decide)
  norm_num [walkWeight, transverseLoop, ha, hb, hc]

private theorem axial_weight : walkWeight witnessWeight axialLoop = 1 := by
  have he : witnessWeight letterE = 1 := ite_eq_right (by decide)
  have hw : witnessWeight letterW = 1 := ite_eq_right (by decide)
  norm_num [walkWeight, axialLoop, he, hw]

private theorem witness_not_central : ¬ Central witnessWeight := by
  intro h
  have eqWeight := h interiorStart transverseLoop axialLoop transverse_legal axial_legal
    rfl (transverse_returns.trans axial_returns.symm)
  rw [transverse_weight, axial_weight] at eqWeight
  norm_num at eqWeight

theorem result : ¬ claim := by
  intro h
  exact witness_not_central
    (h 3 witnessSteps witnessWeight witness_positive (fun _ => 1) 1 witness_unit_scalings).1

end D5.S1.Words.LatticePaths.CourtielConjecture21Refutation
