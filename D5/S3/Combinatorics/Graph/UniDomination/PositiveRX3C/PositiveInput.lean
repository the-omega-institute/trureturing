/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveInput
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Input for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveInputBody

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

namespace Foucaud45946.PositiveMachine
open Complexity
open Complexity.StackMachine (set)
open GraphDomination45946.MachinePadding (Unary)
open PositiveExactOne (Formula Triple)
open Block

theorem run_prepareInput (w : Word) :
    ∃ out, Run prepareInput (start w) (parsedInput w).isSome out (inputCost w.length) ∧
      ∀ g, parsedInput w = some g → out = inputFrame w g := by
  let r := start w
  let s := set r 8 (Unary w.length)
  let t := set s 8 (Unary (w.length+1))
  have e₁ : Run (measure 0 8 23) r true s (5*w.length+6) := by
    simpa [r,s,start] using run_measure r 0 8 23 (by decide) (by decide) (by decide)
      (by simp [r,start])
  have e₂ : Run (push 8 true) s true t 2 := by
    simpa [s,t,List.replicate_succ] using run_push s 8 true
  have e₃ := run_parse t 0 13 (by decide)
  have h0 : t 0 = w := by simp [t,s,r,start]
  have h13 : t 13 = [] := by simp [t,s,r,start]
  cases h : SAT.readNat w with
  | none =>
    simp only [StackParse.readUnaryResult,h0,h13,h,List.length_nil,Nat.zero_add] at e₃
    refine ⟨set (set t 0 []) 13 (Unary w.length),?_,by simp [parsedInput,h]⟩
    simp only [prepareInput,beginInput,parsedInput,h,Option.bind_eq_bind,Option.bind_none,Option.isSome_none]
    exact ((e₁.then (e₂.then e₃)).failed _).weaken (by unfold inputCost; omega)
  | some p =>
    obtain ⟨n,body⟩ := p
    have hl := readNat_bounds h
    simp only [StackParse.readUnaryResult,h0,h13,h,List.length_nil,Nat.zero_add] at e₃
    let u := set (set (set (start body) 8 (Unary (w.length+1))) 13 (Unary n)) 0 body
    have hu : set (set t 0 body) 13 (Unary n) = u := by
      funext j
      by_cases h0 : j = 0 <;> by_cases h8 : j = 8 <;> by_cases h13 : j = 13 <;>
        simp_all [u,t,s,r,start,StackMachine.set]
    rw [hu] at e₃
    obtain ⟨out,e₄,ho⟩ := run_endInput w body n hl
    refine ⟨out,?_,?_⟩
    · simp only [parsedInput,h,Option.bind_eq_bind,Option.bind_some,prepareInput,beginInput]
      have e := (e₁.then (e₂.then e₃)).then e₄
      refine e.weaken ?_
      unfold inputCost
      have hh := Nat.mul_le_mul_right (60*w.length+81) (show n ≤ w.length by omega)
      omega
    · intro g hg
      have hdecode : PositiveExactOne.decode w = some g := by
        rw [parsedInput_eq] at hg
        cases hd : PositiveExactOne.decode w with
        | none => simp [hd] at hg
        | some v =>
          by_cases hv : v.all (fun t => decide t.Distinct) = true
          · have he : v = g := by simpa [-List.all_eq_true,hd,hv] using hg
            simp [hd,he]
          · simp [-List.all_eq_true,hd,Bool.eq_false_iff.mpr hv] at hg
      have hw := (PositiveExactOne.decode_eq_some_iff w g).mp hdecode
      have hh := h
      rw [hw,encode_fields,SAT.readNat_writeNat] at hh
      have hh' := Option.some.inj hh
      exact ho g (by simpa [parsedInput,h,checkedMany] using hg) hw
        (congrArg Prod.fst hh').symm (congrArg Prod.snd hh').symm

end Foucaud45946.PositiveMachine
