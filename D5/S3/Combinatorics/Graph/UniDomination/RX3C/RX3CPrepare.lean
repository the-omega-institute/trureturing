/- GID: D5/S3/Combinatorics/Graph/UniDomination/RX3C/RX3CPrepare
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: RX3 C Prepare for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.RX3C.RX3CEmission

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace Foucaud45946.Machine
open Complexity StackProgram GraphDomination45946.MachinePadding CellBlock
open Complexity.StackMachine (set)

def writeWord (j : CellReg) (word : Word) : CellBlock :=
  ⟨StackControl.write j word, StackControl.writeEncoding word⟩

theorem run_writeWord (r : CellRegisters) (j : CellReg) (word : Word) :
    Run (writeWord j word) r true (set r j (word ++ r j)) (2*word.length+1) :=
  ⟨_, le_rfl, StackControl.exec_write j word r⟩

private def popBit (j : CellReg) : CellBlock :=
  ⟨StackProgram.pop j, Encoding.bool⟩

private theorem run_popBit (r : CellRegisters) (j : CellReg) (a : Nat)
    (h : r j = Unary a) :
    Run (popBit j) r true (set r j (Unary (a-1))) 2 := by
  refine ⟨2,le_rfl,?_⟩
  change Exec (StackProgram.pop j) false r 2 _
  cases a <;> simpa [h,List.replicate_succ] using exec_pop j r

def squareRegisters (src dst : CellReg) : CellBlock :=
  copy src 1 5 >>>₁ mulAdd src 1 dst 2 5

def squareCost (n : Nat) := 5*n+6+(n*(7*n+9)+2)

theorem squareCost_polynomial : PolynomialBound squareCost := by
  have h₁ := (PolynomialBound.constant 5).mul PolynomialBound.identity
  have h₂ := (PolynomialBound.constant 7).mul PolynomialBound.identity
  exact (h₁.add (PolynomialBound.constant 6)).add
    ((PolynomialBound.identity.mul (h₂.add (PolynomialBound.constant 9))).add (PolynomialBound.constant 2))

theorem run_squareRegisters (r : CellRegisters) (src dst : CellReg) (n : Nat)
    (hₛ₁ : src ≠ 1) (hₛ₂ : src ≠ 2) (hₛ₅ : src ≠ 5) (hₛd : src ≠ dst)
    (hd₁ : dst ≠ 1) (hd₂ : dst ≠ 2) (hd₅ : dst ≠ 5)
    (hs : r src = Unary n) (hd : r dst = [])
    (h₁ : r 1 = []) (h₂ : r 2 = []) (h₅ : r 5 = []) :
    Run (squareRegisters src dst) r true (set r dst (Unary (n*n))) (squareCost n) := by
  let s := set r 1 (Unary n)
  have e := run_copy src 1 5 hₛ₁ hₛ₅ (by decide) r h₅
  rw [h₁,hs] at e
  have f := run_mulAdd src 1 dst 2 5 hₛ₁ hₛd hₛ₂ hₛ₅ hd₁.symm (by decide)
    (by decide) hd₂ hd₅ (by decide) s n n 0 (by simp [s]) (by simpa [s,hₛ₁] using hs)
    (by simpa [s,hd₁] using hd) (by simpa [s] using h₂) (by simpa [s] using h₅)
  have he : set (set s 1 []) dst (Unary (0+n*n)) = set r dst (Unary (n*n)) := by
    simp [s, ← h₁]
  rw [he] at f
  simpa [squareRegisters, squareCost,s] using e.then f

def parameterProgram : CellBlock :=
  writeWord 2 (Unary 3) >>>₁ copy 6 1 5 >>>₁ divmod 1 2 8 9 >>>₁ clear 2 >>>₁
    mulAdd 6 1 3 4 5 >>>₁ copy 3 1 5 >>>₁ mulAdd 8 1 4 2 5 >>>₁
    popBit 8 >>>₁ transfer 8 14 >>>₁ push 14 false >>>₁
    transfer 3 14 >>>₁ push 14 false >>>₁ transfer 4 14

theorem run_parameterProgram (r : CellRegisters) (p : Nat) (hp : 8 ≤ p)
    (hw : WorkEmpty r) (h₆ : r 6 = Unary p) (h₁₄ : r 14 = []) :
    Run parameterProgram r true (set r 14 (parameters p)) (100*(p+1)^2) := by
  let q := p/3
  let k := p%3
  let c := gadgetBonusCount p
  let d := gadgetBoundary p
  let a := gadgetBase p
  have hq : a+1 = q := by dsimp [a,gadgetBase,q]; omega
  have hc : k*p = c := rfl
  have hd : c*q = d := by dsimp only [d,gadgetBoundary]; rw [← hq]
  have h₁ := hw 1 (by decide)
  have h₂ := hw 2 (by decide)
  have h₃ := hw 3 (by decide)
  have h₄ := hw 4 (by decide)
  have h₅ := hw 5 (by decide)
  have h₈ := hw 8 (by decide)
  have h₉ := hw 9 (by decide)
  let s₁ := set r 2 (Unary 3)
  let s₂ := set s₁ 1 (Unary p)
  let s₃ := set (set s₁ 1 (Unary k)) 8 (Unary q)
  let s₄ := set (set r 1 (Unary k)) 8 (Unary q)
  let s₅ := set (set r 8 (Unary q)) 3 (Unary c)
  let s₆ := set s₅ 1 (Unary c)
  let s₇ := set s₅ 4 (Unary d)
  let s₈ := set s₇ 8 (Unary a)
  let s₉ := set (set s₇ 8 []) 14 (Unary a)
  let s₁₀ := set s₉ 14 (false :: Unary a)
  let s₁₁ := set (set s₁₀ 3 []) 14 (Unary c ++ false :: Unary a)
  let s₁₂ := set s₁₁ 14 (false :: (Unary c ++ false :: Unary a))
  have e₁ : Run (writeWord 2 (Unary 3)) r true s₁ 7 := by
    simpa [s₁,h₂] using run_writeWord r 2 (Unary 3)
  have e₂ : Run (copy 6 1 5) s₁ true s₂ (5*p+6) := by
    simpa [s₂,s₁,h₁,h₆] using run_copy 6 1 5 (by decide) (by decide) (by decide) s₁ (by simp [s₁,h₅])
  have e₃ : Run (divmod 1 2 8 9) s₂ true s₃ (18*p+34) := by
    simpa [s₃,s₂,q,k] using run_divmod_linear 1 2 8 9 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) s₂ p 3 0 (by decide) (by simp [s₂])
      (by simp [s₂,s₁]) (by simp [s₂,s₁,h₈]) (by simp [s₂,s₁,h₉])
  have e₄ : Run (clear 2) s₃ true s₄ 5 := by
    have h : set s₃ 2 [] = s₄ := by
      funext j; fin_cases j <;> simp [s₃,s₁,s₄,h₂]
    simpa [s₃,s₁,h] using run_clear 2 s₃
  have e₅ : Run (mulAdd 6 1 3 4 5) s₄ true s₅ (k*(7*p+9)+2) := by
    have h : set (set s₄ 1 []) 3 (Unary c) = s₅ := by
      funext j; fin_cases j <;> simp [s₄,s₅,h₁]
    simpa only [Nat.zero_add,hc,h] using run_mulAdd 6 1 3 4 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) s₄ k p 0
      (by simp [s₄]) (by simp [s₄,h₆]) (by simp [s₄,h₃])
      (by simp [s₄,h₄]) (by simp [s₄,h₅])
  have e₆ : Run (copy 3 1 5) s₅ true s₆ (5*c+6) := by
    simpa [s₆,s₅,h₁] using run_copy 3 1 5 (by decide) (by decide) (by decide) s₅ (by simp [s₅,h₅])
  have e₇ : Run (mulAdd 8 1 4 2 5) s₆ true s₇ (c*(7*q+9)+2) := by
    have h : set (set s₆ 1 []) 4 (Unary d) = s₇ := by
      funext j; fin_cases j <;> simp [s₆,s₅,s₇,h₁]
    simpa only [Nat.zero_add,hd,h] using run_mulAdd 8 1 4 2 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) s₆ c q 0
      (by simp [s₆]) (by simp [s₆,s₅]) (by simp [s₆,s₅,h₄])
      (by simp [s₆,s₅,h₂]) (by simp [s₆,s₅,h₅])
  have e₈ : Run (popBit 8) s₇ true s₈ 2 := by
    have h : q-1 = a := by omega
    simpa only [h,s₈] using run_popBit s₇ 8 q (by simp [s₇,s₅])
  have e₉ : Run (transfer 8 14) s₈ true s₉ (2*a+2) := by
    have h : set (set s₈ 8 []) 14 (Unary a) = s₉ := by simp [s₈,s₉]
    simpa only [Nat.add_zero,h] using run_add 8 14 (by decide) s₈ a 0 (by simp [s₈])
      (by simp [s₈,s₇,s₅,h₁₄])
  have e₁₀ : Run (push 14 false) s₉ true s₁₀ 2 := by simpa [s₁₀,s₉] using run_push 14 false s₉
  have e₁₁ : Run (transfer 3 14) s₁₀ true s₁₁ (2*c+2) := by
    simpa [s₁₁,s₁₀,s₉,s₇,s₅] using run_transfer 3 14 (by decide) s₁₀
  have e₁₂ : Run (push 14 false) s₁₁ true s₁₂ 2 := by simpa [s₁₂,s₁₁] using run_push 14 false s₁₁
  have e₁₃ : Run (transfer 4 14) s₁₂ true (set r 14 (parameters p)) (2*d+2) := by
    have hD : s₁₂ 4 = Unary d := by simp [s₁₂,s₁₁,s₁₀,s₉,s₇]
    have hP : (s₁₂ 4).reverse ++ s₁₂ 14 = parameters p := by
      rw [hD]
      simp [s₁₂,c,d,a,parameters]
    have h : set (set s₁₂ 4 []) 14 (parameters p) = set r 14 (parameters p) := by
      funext j; fin_cases j <;> simp [s₁₂,s₁₁,s₁₀,s₉,s₇,s₅,h₃,h₄,h₈]
    have e := run_transfer 4 14 (by decide) s₁₂
    rw [hP,h,hD,List.length_replicate] at e
    exact e
  have hK : k ≤ 2 := by dsimp [k]; omega
  have hQ : q ≤ p := Nat.div_le_self _ _
  have hA : a ≤ p := (Nat.sub_le _ _).trans hQ
  have hC : c ≤ 2*p := by rw [← hc]; exact Nat.mul_le_mul_right p hK
  have hD : d ≤ p*p := by
    have h := sourceOrder_arithmetic p hp
    dsimp [d]
    omega
  have hₖ := Nat.mul_le_mul_right (7*p+9) hK
  have hmul : c*(7*q+9) = 7*(c*q)+9*c := by ring
  have hsmall : c*(7*q+9) ≤ 7*(p*p)+18*p := by rw [hmul,hd]; omega
  have e := e₁.then (e₂.then (e₃.then (e₄.then (e₅.then (e₆.then (e₇.then
    (e₈.then (e₉.then (e₁₀.then (e₁₁.then (e₁₂.then e₁₃)))))))))))
  exact e.weaken (by nlinarith only [hₖ,hsmall,hC,hD,hA])

def prepareArithmetic : CellBlock :=
  squareRegisters 6 7 >>>₁ squareRegisters 7 10 >>>₁ parameterProgram >>>₁ clear 6

def arithmeticCost (p : Nat) : Nat := squareCost p + squareCost (p*p) + 100*(p+1)^2 + p + 2

theorem arithmeticCost_polynomial : PolynomialBound arithmeticCost :=
  (((squareCost_polynomial.add (squareCost_polynomial.comp
    (PolynomialBound.identity.mul PolynomialBound.identity))).add ((PolynomialBound.constant 100).mul
    ((PolynomialBound.identity.add (PolynomialBound.constant 1)).pow 2))).add
    PolynomialBound.identity).add (PolynomialBound.constant 2)

theorem run_prepareArithmetic (r : CellRegisters) (p : Nat) (hp : 8 ≤ p)
    (hw : WorkEmpty r) (h₆ : r 6 = Unary p) (h₇ : r 7 = [])
    (h₁₀ : r 10 = []) (h₁₄ : r 14 = []) :
    let frame := set (set r 7 (Unary (p*p))) 14 (parameters p)
    Run prepareArithmetic r true (cellState frame 0 ((p*p)*(p*p)) (frame 12)) (arithmeticCost p) := by
  let n := p*p
  let s := set r 7 (Unary n)
  let u := set s 10 (Unary (n*n))
  let v := set u 14 (parameters p)
  have e₁ := run_squareRegisters r 6 7 p (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h₆ h₇ (hw 1 (by decide)) (hw 2 (by decide)) (hw 5 (by decide))
  have e₂ := run_squareRegisters s 7 10 n (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simp [s]) (by simp [s,h₁₀])
    (by simp [s,hw 1 (by decide)]) (by simp [s,hw 2 (by decide)]) (by simp [s,hw 5 (by decide)])
  have hu : WorkEmpty u := by
    intro j hj
    fin_cases j <;> simp_all [u,s,cellWork,WorkEmpty]
  have e₃ := run_parameterProgram u p hp hu (by simp [u,s,h₆]) (by simp [u,s,h₁₄])
  have e₄ := run_clear 6 v
  have h : set v 6 [] = cellState (set s 14 (parameters p)) 0 (n*n) (r 12) := by
    funext j
    fin_cases j <;> simp [s,u,v,cellState]
  rw [h] at e₄
  have ec : v 6 = Unary p := by simp [v,u,s,h₆]
  rw [ec,List.length_replicate] at e₄
  exact (e₁.then (e₂.then (e₃.then e₄))).weaken (by dsimp [arithmeticCost,n]; omega)

end Foucaud45946.Machine
