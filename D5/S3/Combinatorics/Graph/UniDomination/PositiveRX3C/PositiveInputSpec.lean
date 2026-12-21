/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveInputSpec
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Input Spec for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveParser
import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveLabelSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

namespace Foucaud45946.PositiveMachine
open Complexity
open Complexity.StackMachine (set)
open GraphDomination45946.MachinePadding (Unary)
open PositiveExactOne (Formula Triple)
open Block

def checkedMany (n : Nat) (w : Word) := SAT.readMany checkedTriple n w

theorem checkedMany_eq (n : Nat) (w : Word) :
    checkedMany n w = (SAT.readMany PositiveExactOne.readTriple n w).bind
      (fun (g, tail) => if g.all (fun t => decide t.Distinct) then some (g,tail) else none) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    unfold checkedMany at *
    cases h₁ : PositiveExactOne.readTriple w with
    | none => simp [SAT.readMany,checkedTriple,h₁]
    | some p =>
      obtain ⟨t,rest⟩ := p
      by_cases h : t.Distinct
      · simp only [SAT.readMany, checkedTriple, h₁, h, ite_true, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def]
        rw [ih]
        cases h₂ : SAT.readMany PositiveExactOne.readTriple n rest with
        | none => rfl
        | some p =>
          obtain ⟨g,tail⟩ := p
          cases h₃ : g.all (fun t => decide t.Distinct) <;>
            simp [-List.all_eq_true,h,h₃]
      · simp only [SAT.readMany, checkedTriple, h₁, h, ite_false, Option.bind_eq_bind,
          Option.bind_some, Option.bind_none, Option.pure_def]
        cases h₂ : SAT.readMany PositiveExactOne.readTriple n rest <;>
          simp [h]

def parsedInput (w : Word) : Option Formula := do
  let (n, body) ← SAT.readNat w
  let (g, tail) ← checkedMany n body
  if tail = [] then some g else none

theorem parsedInput_eq (w : Word) :
    parsedInput w = (PositiveExactOne.decode w).bind
      (fun g => if g.all (fun t => decide t.Distinct) then some g else none) := by
  unfold parsedInput PositiveExactOne.decode PositiveExactOne.readFormula SAT.readList
  cases h : SAT.readNat w with
  | none => simp [h]
  | some p =>
    obtain ⟨n,w⟩ := p
    simp only [h,Option.bind_eq_bind,Option.bind_some,checkedMany_eq]
    cases ht : SAT.readMany PositiveExactOne.readTriple n w with
    | none => rfl
    | some p =>
      obtain ⟨g,tail⟩ := p
      cases tail <;> cases hg : g.all (fun t => decide t.Distinct) <;> simp [-List.all_eq_true,ht,hg]

theorem reduce_parsed (w : Word) :
    reduce w = match parsedInput w with
      | none => noWord
      | some g => Positive.toRX3CWord (indexed g w.length) := by
  rw [parsedInput_eq]
  cases h : PositiveExactOne.decode w with
  | none => simp [reduce,h]
  | some g =>
    cases hg : g.all (fun t => decide t.Distinct) <;> simp [-List.all_eq_true,reduce,h,hg]

def start (w : Word) : State := fun j => if j = 0 then w else []

def inputFrame (w : Word) (g : Formula) : State :=
  set (set (set (start []) 8 (Unary (w.length+1))) 11 (fieldWords (fields g))) 13 (Unary g.length)

def beginInput : Block := measure 0 8 23 >>>₂ push 8 true >>>₂ parse 0 13

def endInput : Block :=
  copy 0 11 23 >>>₂ copy 0 20 23 >>>₂ copy 13 21 23 >>>₂
    checkClauses >>>₂ empty 20 >>>₂ clear 0

def prepareInput : Block := beginInput >>>₂ endInput

def inputCost (n : Nat) := n*(60*n+81)+28*n+60

theorem inputCost_polynomial : PolynomialBound inputCost := by
  have a := PolynomialBound.identity
  have b := ((PolynomialBound.constant 60).mul a).add (PolynomialBound.constant 81)
  exact ((a.mul b).add ((PolynomialBound.constant 28).mul a)).add (PolynomialBound.constant 60)

end Foucaud45946.PositiveMachine
