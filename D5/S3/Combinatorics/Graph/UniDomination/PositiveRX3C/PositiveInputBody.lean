/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveInputBody
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Input Body for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveInputSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

namespace Foucaud45946.PositiveMachine
open Complexity
open Complexity.StackMachine (set)
open GraphDomination45946.MachinePadding (Unary)
open PositiveExactOne (Formula Triple)
open Block

theorem run_endInput (w body : Word) (n : Nat) (hl : n+body.length < w.length) :
    let r := set (set (set (start body) 8 (Unary (w.length+1))) 13 (Unary n)) 0 body
    let test := (checkedMany n body).bind (fun (g, tail) => if tail = [] then some g else none)
    ∃ out, Run endInput r test.isSome out (n*(60*w.length+81)+13*w.length+30) ∧
      ∀ g, test = some g → w = PositiveExactOne.encode g →
        n = g.length → body = fieldWords (fields g) → out = inputFrame w g := by
  let r := set (set (set (start body) 8 (Unary (w.length+1))) 13 (Unary n)) 0 body
  let s := set r 11 body
  let t := set s 20 body
  let u := set t 21 (Unary n)
  have e₁ : Run (copy 0 11 23) r true s (5*body.length+6) := by
    simpa [r,s,start] using run_copy r 0 11 23 (by decide) (by decide) (by decide)
      (by simp [r,start])
  have e₂ : Run (copy 0 20 23) s true t (5*body.length+6) := by
    simpa [r,s,t,start] using run_copy s 0 20 23 (by decide) (by decide) (by decide)
      (by simp [r,s,start])
  have e₃ : Run (copy 13 21 23) t true u (5*n+6) := by
    simpa [r,s,t,u,start] using run_copy t 13 21 23 (by decide) (by decide) (by decide)
      (by simp [r,s,t,start])
  obtain ⟨v,e₄,hv⟩ := run_checkClauses u n w.length (by simp [u])
    (by simp [u,t]; omega) (by simp [u,t,s,r,start]) (by simp [u,t,s,r,start])
    (by simp [u,t,s,r,start]) (by simp [u,t,s,r,start])
  have hh : u 20 = body := by simp [u,t]
  rw [hh] at e₄ hv
  cases h : checkedMany n body with
  | none =>
    change SAT.readMany checkedTriple n body = none at h
    rw [h] at e₄
    refine ⟨v,?_,by simp [checkedMany,h]⟩
    simp only [checkedMany,h,Option.bind_none,Option.isSome_none]
    unfold endInput
    exact (e₁.then (e₂.then (e₃.then (e₄.failed _)))).weaken (by omega)
  | some p =>
    obtain ⟨g,tail⟩ := p
    change SAT.readMany checkedTriple n body = some (g,tail) at h
    have ev := hv g tail h
    rw [h,ev] at e₄
    let v := set (set u 21 []) 20 tail
    have e₅ := run_empty v 20
    have et : v 20 = tail := by simp [v]
    rw [et] at e₅
    by_cases ht : tail = []
    · rw [decide_eq_true ht] at e₅
      let out := set v 0 []
      have e₆ := run_clear v 0
      have e0 : v 0 = body := by simp [v,u,t,s,r]
      rw [e0] at e₆
      refine ⟨out,?_,?_⟩
      · simp only [checkedMany,h,Option.bind_some,ht,ite_true,Option.isSome_some]
        unfold endInput
        exact (e₁.then (e₂.then (e₃.then (e₄.then (e₅.then e₆))))).weaken (by omega)
      · intro g' hg hw hn hbody
        have eq : g = g' := by simpa [checkedMany,h,ht] using hg
        rw [← eq] at hw hn hbody ⊢
        funext j
        by_cases h0 : j = 0 <;> by_cases h8 : j = 8 <;> by_cases h11 : j = 11 <;>
          by_cases h13 : j = 13 <;> by_cases h20 : j = 20 <;> by_cases h21 : j = 21 <;>
            simp_all [out,v,u,t,s,r,inputFrame,start,StackMachine.set]
    · rw [decide_eq_false ht] at e₅
      refine ⟨v,?_,by simp [checkedMany,h,ht]⟩
      simp only [checkedMany,h,Option.bind_some,ht,ite_false,Option.isSome_none]
      unfold endInput
      exact (e₁.then (e₂.then (e₃.then (e₄.then (e₅.failed _))))).weaken (by omega)

end Foucaud45946.PositiveMachine
