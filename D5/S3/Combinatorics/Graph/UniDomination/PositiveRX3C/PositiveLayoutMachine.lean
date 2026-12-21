/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveLayoutMachine
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Layout Machine for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveInputSpec
import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveAddresses
import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveEmission

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

namespace Foucaud45946.PositiveMachine
open Complexity
open Complexity.StackMachine (set)
open GraphDomination45946.MachinePadding (Unary)
open PositiveExactOne (Formula)
open Block

def dimension (g : Formula) : Nat := 3 * Positive.parameter g.length

theorem dimension_eq (g : Formula) : dimension g = 210*(g.length+1) := by
  rw [dimension,Positive.parameter_eq]
  omega

def dimensionBlock (a : Fin 5 ↪ Fin 32) (factor : Nat) : Block :=
  copy 13 (operands a 1) 23 >>>₂ affine a factor factor

theorem run_dimensionBlock (a : Fin 5 ↪ Fin 32) (r : State) (m factor : Nat)
    (h₁ : r 13 = Unary m) (hwork : r 23 = []) (hc : r (operands a 1) = [])
    (hd : r (operands a 2) = []) (hb : r (operands a 0) = [])
    (h₃ : r (operands a 3) = []) (h₄ : r (operands a 4) = [])
    (hne : (13 : Reg) ≠ operands a 1) (hs : operands a 1 ≠ (23 : Reg)) :
    Run (dimensionBlock a factor) r true (set r (operands a 2) (Unary (factor*(m+1))))
      (5*m+6+m*(7*factor+9)+3*factor+10) := by
  let c := operands a 1
  let d := operands a 2
  let s := set r c (Unary m)
  have nc (j : Fin 15) (hj : j ≠ 1) : operands a j ≠ c := operand_ne a hj
  have hc' : r c = [] := hc
  have ed : s (operands a 2) = [] := by simp [s,nc 2 (by decide),hd]
  have e₁ : Run (copy 13 c 23) r true s (5*m+6) := by
    simpa [s,h₁,hc'] using run_copy r 13 c 23 hne (by decide) hs hwork
  have e₂ := run_affine a s m factor factor (by simp [s,c]) (by simp [s,nc 0 (by decide),hb])
    (by simp [s,nc 3 (by decide),h₃]) (by simp [s,nc 4 (by decide),h₄])
  have ec : set s c [] = r := by simp [s,← hc']
  change Run _ _ _ (set (set s c []) d _) _ at e₂
  rw [ec,ed,List.length_nil,Nat.zero_add,show factor+m*factor = factor*(m+1) by ring] at e₂
  exact (e₁.then e₂).weaken (by omega)

def squareWidth : Block :=
  copy 9 29 23 >>>₂ multiplyAdd args![9,29,10,24,25]

theorem run_squareWidth (r : State) (n : Nat) (h9 : r 9 = Unary n)
    (h29 : r 29 = []) (h10 : r 10 = []) (h23 : r 23 = []) (h24 : r 24 = [])
    (h25 : r 25 = []) :
    Run squareWidth r true (set r 10 (Unary (n*n))) (n*(7*n+14)+8) := by
  let s := set r 29 (Unary n)
  have e₁ : Run (copy 9 29 23) r true s (5*n+6) := by
    simpa [s,h9,h29] using run_copy r 9 29 23 (by decide) (by decide) (by decide) h23
  have e₂ := run_multiplyAdd args![9,29,10,24,25] s 0 n n
    (by change s 10 = []; simp [s,h10]) (by change s 29 = _; simp [s])
    (by change s 9 = _; simp [s,h9]) (by change s 24 = []; simp [s,h24])
    (by change s 25 = []; simp [s,h25])
  have h₁ : operands args![9,29,10,24,25] 1 = 29 := rfl
  have h₂ : operands args![9,29,10,24,25] 2 = 10 := rfl
  have eq : set s 29 [] = r := by simp [s,← h29]
  rw [h₁,h₂,eq,Nat.zero_add] at e₂
  exact (e₁.then e₂).weaken (by nlinarith only [Nat.zero_le n])

def layout : Block :=
  dimensionBlock args![17,29,7,24,25] 70 >>>₂
    dimensionBlock args![17,29,9,24,25] 210 >>>₂
    dimensionBlock args![17,29,14,24,25] 15 >>>₂ squareWidth

def layoutState (w : Word) (g : Formula) : State :=
  set (set (set (inputFrame w g) 7 (Unary (Positive.parameter g.length)))
    9 (Unary (dimension g))) 14 (Unary (slotCount g))

def layoutCost (b : Nat) :=
  3000*(b+1)+(210*(b+1))*(7*(210*(b+1))+14)

theorem layoutCost_polynomial : PolynomialBound layoutCost := by
  have e := PolynomialBound.identity.add (PolynomialBound.constant 1)
  have d := (PolynomialBound.constant 210).mul e
  exact ((PolynomialBound.constant 3000).mul e).add
    (d.mul (((PolynomialBound.constant 7).mul d).add (PolynomialBound.constant 14)))

theorem run_layout (w : Word) (g : Formula) (hm : g.length ≤ w.length) :
    Run layout (inputFrame w g) true
      (emissionState (layoutState w g) 0 (dimension g * dimension g) []) (layoutCost w.length) := by
  let r := inputFrame w g
  let s := set r 7 (Unary (Positive.parameter g.length))
  let t := set s 9 (Unary (dimension g))
  let u := set t 14 (Unary (slotCount g))
  have e₁ := run_dimensionBlock args![17,29,7,24,25] r g.length 70 (by simp [r,inputFrame])
    (by simp [r,inputFrame,start]) rfl rfl rfl rfl rfl (by decide) (by decide)
  have e₂ := run_dimensionBlock args![17,29,9,24,25] s g.length 210 (by simp [s,r,inputFrame])
    (by simp [s,r,inputFrame,start]) rfl rfl rfl rfl rfl (by decide) (by decide)
  have e₃ := run_dimensionBlock args![17,29,14,24,25] t g.length 15 (by simp [t,s,r,inputFrame])
    (by simp [t,s,r,inputFrame,start]) rfl rfl rfl rfl rfl (by decide) (by decide)
  have e₄ := run_squareWidth u (dimension g) (by simp [u,t]) rfl rfl rfl rfl rfl
  have h₁ : operands args![17,29,7,24,25] 2 = 7 := rfl
  have h₂ : operands args![17,29,9,24,25] 2 = 9 := rfl
  have h₃ : operands args![17,29,14,24,25] 2 = 14 := rfl
  rw [h₁,← Positive.parameter_eq] at e₁
  rw [h₂,← dimension_eq] at e₂
  rw [h₃,show 15*(g.length+1) = slotCount g by rfl] at e₃
  have eu : u = layoutState w g := rfl
  have eo : set u 10 (Unary (dimension g * dimension g)) =
      emissionState (layoutState w g) 0 (dimension g * dimension g) [] := by
    rw [← eu]
    have h6 : set u 6 [] = u := StackWords.set_unchanged _ _
    have h12 : set (set u 10 (Unary (dimension g * dimension g))) 12 [] =
        set u 10 (Unary (dimension g * dimension g)) := StackWords.set_unchanged _ _
    unfold emissionState
    rw [show Unary 0 = [] by rfl,h6,h12]
  rw [eo] at e₄
  have e := e₁.then (e₂.then (e₃.then e₄))
  refine (show Run layout _ true _ _ from e).weaken ?_
  have hd : dimension g ≤ 210*(w.length+1) := by rw [dimension_eq]; omega
  have hmul := Nat.mul_le_mul hd (show 7*dimension g+14 ≤ 7*(210*(w.length+1))+14 by omega)
  unfold layoutCost
  omega

end Foucaud45946.PositiveMachine
