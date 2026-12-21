/- GID: D5/S3/Combinatorics/Graph/UniDomination/RX3C/RX3CParser
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: RX3 C Parser for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.RX3C.RX3CPrepare

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace Foucaud45946.Machine
open Complexity StackProgram GraphDomination45946 GraphDomination45946.MachinePadding CellBlock
open Complexity.StackMachine (set)

def initial (word : Word) : CellRegisters :=
  fun j => if j = 0 then word else []

def sourceFrame (p : Nat) (data : Word) : CellRegisters :=
  set (set (set (initial []) 6 (Unary p)) 11 data) 13 (Unary (3*p))

def parsedLayout (word : Word) : Option (Nat × Word) := do
  let (p, data) ← readOrder word
  if data.length = (3*p)*(3*p) then some (p,data) else none

private def tripleOrder : CellBlock :=
  copy 6 1 5 >>>₁ copy 6 2 5 >>>₁ copy 6 13 5 >>>₁ transfer 1 13 >>>₁ transfer 2 13

private theorem run_tripleOrder (r : CellRegisters) (p : Nat)
    (h₆ : r 6 = Unary p) (h₁ : r 1 = []) (h₂ : r 2 = []) (h₅ : r 5 = [])
    (hm : r 13 = []) :
    Run tripleOrder r true (set r 13 (Unary (3*p))) (19*p+22) := by
  let a := set r 1 (Unary p)
  let b := set a 2 (Unary p)
  let c := set b 13 (Unary p)
  let d := set (set c 1 []) 13 (Unary (p+p))
  have e₁ : Run (copy 6 1 5) r true a (5*p+6) := by
    simpa [h₆,h₁,a] using run_copy 6 1 5 (by decide) (by decide) (by decide) r h₅
  have e₂ : Run (copy 6 2 5) a true b (5*p+6) := by
    simpa [a,b,h₆,h₂] using run_copy 6 2 5 (by decide) (by decide) (by decide) a (by simp [a,h₅])
  have e₃ : Run (copy 6 13 5) b true c (5*p+6) := by
    simpa [a,b,c,h₆,hm] using run_copy 6 13 5 (by decide) (by decide) (by decide) b (by simp [a,b,h₅])
  have e₄ : Run (transfer 1 13) c true d (2*p+2) :=
    run_add 1 13 (by decide) c p p (by simp [a,b,c]) (by simp [c])
  have e₅ : Run (transfer 2 13) d true (set r 13 (Unary (3*p))) (2*p+2) := by
    have he : set (set d 2 []) 13 (Unary (p+(p+p))) = set r 13 (Unary (3*p)) := by
      funext j
      fin_cases j <;> simp [a,b,c,d,h₁,h₂,show p+(p+p)=3*p by omega]
    simpa only [he] using run_add 2 13 (by decide) d p (p+p) (by simp [a,b,c,d]) (by simp [d])
  exact (e₁.then (e₂.then (e₃.then (e₄.then e₅)))).weaken (by omega)

private def checkShape : CellBlock :=
  ⟨MachineVerifier.sameLength 0 10, Encoding.fin 4⟩

private def movePayload : CellBlock :=
  ⟨StackControl.moveWord 0 11 5, StackControl.moveEncoding⟩

def parser : CellBlock :=
  parse 0 6 >>>₁ tripleOrder >>>₁ squareRegisters 13 10 >>>₁
    copy 0 11 5 >>>₁ checkShape

def parserCost (n : Nat) : Nat := 33*n+40+squareCost (3*n)

theorem parserCost_polynomial : PolynomialBound parserCost :=
  (((PolynomialBound.constant 33).mul PolynomialBound.identity).add (PolynomialBound.constant 40)).add
    (squareCost_polynomial.comp ((PolynomialBound.constant 3).mul PolynomialBound.identity))

theorem squareCost_mono {m n : Nat} (h : m ≤ n) : squareCost m ≤ squareCost n := by
  unfold squareCost
  gcongr

theorem run_parser (word : Word) :
    ∃ out, Run parser (initial word) (parsedLayout word).isSome out (parserCost word.length) ∧
      ∀ p data, parsedLayout word = some (p,data) → out = sourceFrame p data := by
  let r := initial word
  obtain ⟨t,ht,e⟩ := StackParse.readUnary_runs (k := 14) 0 6 (by decide) r
  have h₀ : r 0 = word := rfl
  have h₆ : r 6 = [] := rfl
  rw [h₀,h₆,List.length_nil,Nat.zero_add] at ht
  cases h : readOrder word with
  | none =>
    let s := set (set r 0 []) 6 (Unary word.length)
    have e₁ : Exec (StackParse.readUnary 0 6) (StackParse.readUnary (k := 14) 0 6).start
        r t (false,s) := by
      simpa [h₀,s,StackParse.readUnaryResult,MachineVerifier.readNat_eq_readOrder,h] using e
    refine ⟨s, ?_, by simp [parsedLayout,h]⟩
    have ex := exec_seq_failure (StackParse.readUnary (k := 14) 0 6)
      (tripleOrder >>>₁ squareRegisters 13 10 >>>₁ copy 0 11 5 >>>₁ checkShape).program e₁
    exact ⟨t,by unfold parserCost; omega,by simpa [parser, CellBlock.seq, StackProgram.seq, parse, parsedLayout,h] using ex⟩
  | some pair =>
    obtain ⟨p,data⟩ := pair
    let s := set (set r 0 data) 6 (Unary p)
    let u := set s 13 (Unary (3*p))
    let v := set u 10 (Unary ((3*p)*(3*p)))
    let w := set v 11 data
    have e₁ : Run (parse 0 6) r true s (2*word.length+4) := ⟨t,ht,by
      simpa [parse,h₀,s,StackParse.readUnaryResult,MachineVerifier.readNat_eq_readOrder,h] using e⟩
    have e₂ := run_tripleOrder s p (by simp [s]) (by simp [s,r,initial])
      (by simp [s,r,initial]) (by simp [s,r,initial]) (by simp [s,r,initial])
    have e₃ := run_squareRegisters u 13 10 (3*p) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by simp [u]) (by simp [u,s,r,initial])
      (by simp [u,s,r,initial]) (by simp [u,s,r,initial]) (by simp [u,s,r,initial])
    have e₄ : Run (copy 0 11 5) v true w (5*data.length+6) := by
      simpa [v,u,s,r,initial,w] using run_copy 0 11 5 (by decide) (by decide) (by decide)
        v (by simp [v,u,s,r,initial])
    obtain ⟨time,out,htime,es,ho⟩ := MachineVerifier.exec_sameLength (k := 14) 0 10 (by decide) w
    have w₀ : w 0 = data := by simp [w,v,u,s]
    have w₁₀ : w 10 = Unary ((3*p)*(3*p)) := by simp [w,v]
    rw [w₀,w₁₀,List.length_replicate] at es ho
    rw [w₀] at htime
    have hlen := congrArg List.length (readOrder_spec h)
    simp only [List.length_append,List.length_cons,List.length_replicate] at hlen
    have hcost := squareCost_mono (show 3*p ≤ 3*word.length by omega)
    have e₅ : Run checkShape w (parsedLayout word).isSome out (2*data.length+3) :=
      ⟨time,htime,by
        by_cases hz : data.length = (3*p)*(3*p) <;> simpa [checkShape,parsedLayout,h,hz] using es⟩
    refine ⟨out,(e₁.then (e₂.then (e₃.then (e₄.then e₅)))).weaken ?_,?_⟩
    · unfold parserCost
      omega
    · intro q body hl
      have hd : data.length = (3*p)*(3*p) := by
        by_contra hn
        simp [parsedLayout,h,hn] at hl
      have he : (p,data) = (q,body) := by simpa [parsedLayout,h,hd] using hl
      cases he
      rw [ho hd]
      funext j
      fin_cases j <;> simp [w,v,u,s,r,initial,sourceFrame]

theorem decode_layout {word : Word} {p : Nat} {I : Instance p}
    (h : Instance.decode word = some ⟨p,I⟩) :
    ∃ data, parsedLayout word = some (p,data) ∧ I.bits = payloadBits p data := by
  obtain ⟨data,hr,hl,hb⟩ := Instance.decode_payload h
  exact ⟨data,by simp [parsedLayout,hr,hl],hb⟩

end Foucaud45946.Machine
