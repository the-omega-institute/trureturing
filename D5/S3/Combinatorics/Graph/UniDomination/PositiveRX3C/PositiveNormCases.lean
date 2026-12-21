/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveNormCases
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Norm Cases for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveLabelSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

namespace Foucaud45946.PositiveMachine
open Complexity
open Complexity.StackMachine (set)
open GraphDomination45946.MachinePadding (Unary)
open PositiveExactOne (Formula)
open Block

def normAddBound : Block := copy 8 18 23 >>>₂ transfer 18 19

theorem run_normAddBound (r : State) (b n : Nat) (h8 : r 8 = Unary b)
    (h18 : r 18 = []) (h19 : r 19 = Unary n) (h23 : r 23 = []) :
    Run normAddBound r true (set r 19 (Unary (b+n))) (7*b+8) := by
  let s := set r 18 (Unary b)
  have h₁ : Run (copy 8 18 23) r true s (5*b+6) := by
    simpa [s,h8,h18] using run_copy r 8 18 23 (by decide) (by decide) (by decide) h23
  have h₂ : Run (transfer 18 19) s true (set r 19 (Unary (b+n))) (2*b+2) := by
    have ho : set s 18 [] = r := by simp [s,← h18]
    simpa [s,ho,h19,h18,List.replicate_append_replicate] using run_transfer s 18 19 (by decide)
  exact (h₁.then h₂).weaken (by omega)

def normOrig (v : Nat) : Block :=
  affine args![17,16,18,24,25] 3 v >>>₂ lookupField >>>₂ clear 18

def normDummy (v : Nat) : Block :=
  clear 16 >>>₂ write 19 (Unary v) >>>₂ normAddBound

def normPrime (v : Nat) : Block :=
  affine args![17,16,19,24,25] 3 (3+v) >>>₂ normAddBound

def normCase (tag : Nat) : Block :=
  if tag < 3 then
    choose (compare args![16,13,24,30,31]) (normDummy (tag%3)) (normOrig (tag%3))
  else normPrime (tag%3)

def normTable : List Block := List.ofFn fun k : Fin 15 => normCase (tagAt k.val)

def normalizeLabel : Block :=
  constantDiv args![15,17,16,24,25] 15 >>>₂ dispatch 15 normTable

structure LabelFrame (r : State) (g : Formula) (bound : Nat) : Prop where
  data : r 11 = fieldWords (fields g)
  clauses : r 13 = Unary g.length
  upper : r 8 = Unary (bound+1)
  bodyBound : (fieldWords (fields g)).length ≤ bound
  scratch16 : r 16 = []
  scratch17 : r 17 = []
  scratch18 : r 18 = []
  scratch20 : r 20 = []
  scratch21 : r 21 = []
  scratch22 : r 22 = []
  scratch23 : r 23 = []
  scratch24 : r 24 = []
  scratch25 : r 25 = []

def labelCost (b : Nat) : Nat := (b+1)*(3*b+7)+400*(b+1)

theorem labelCost_polynomial : PolynomialBound labelCost := by
  have a := PolynomialBound.identity.add (PolynomialBound.constant 1)
  have b := ((PolynomialBound.constant 3).mul PolynomialBound.identity).add (PolynomialBound.constant 7)
  exact (a.mul b).add ((PolynomialBound.constant 400).mul a)

theorem run_normCase (r : State) (g : Formula) (bound block tag : Nat)
    (h : LabelFrame (set r 16 []) g bound)
    (hb : r 16 = Unary block) (_ht : tag < 6) (hle : block ≤ g.length)
    (ho : (r 19).length ≤ 10*(bound+1)) :
    Run (normCase tag) r true
      (set (set r 16 []) 19 (Unary (numericLabel g bound block tag)))
      ((bound+1)*(3*bound+7)+100*(bound+1)) := by
  have hG : g.length ≤ bound := by
    have hh := count_le_body (fields g)
    rw [fields_length] at hh
    have := h.bodyBound
    omega
  have h13 : r 13 = Unary g.length := h.clauses
  have h8 : r 8 = Unary (bound+1) := h.upper
  have h11 : r 11 = fieldWords (fields g) := h.data
  have h17 : r 17 = [] := h.scratch17
  have h18 : r 18 = [] := h.scratch18
  have h20 : r 20 = [] := h.scratch20
  have h21 : r 21 = [] := h.scratch21
  have h22 : r 22 = [] := h.scratch22
  have h23 : r 23 = [] := h.scratch23
  have h24 : r 24 = [] := h.scratch24
  have h25 : r 25 = [] := h.scratch25
  by_cases htag : tag < 3
  · have e := run_compare args![16,13,24,30,31] r block g.length hb h13 h24
    change Run _ r _ r _ at e
    by_cases hbl : block < g.length
    · have hx : (fields g)[3*block+tag%3]? =
          some (slot g[block] ⟨tag%3, by omega⟩) := field_at g ⟨block,hbl⟩ ⟨tag%3, by omega⟩
      let x := slot g[block] ⟨tag%3, by omega⟩
      let i := 3*block+tag%3
      let s := set (set r 16 []) 18 (Unary i)
      let t := set s 19 (Unary x)
      have e₁ : Run (affine args![17,16,18,24,25] 3 (tag%3)) r true s
          (((r 18).length+block*30+6+tag%3+10)) := by
        have ee := run_affine args![17,16,18,24,25] r block 3 (tag%3) hb h17 h24 h25
        change Run _ _ _ (set (set r 16 []) 18 (Unary (tag%3+block*3)))
          ((r 18).length+block*30+6+tag%3+10) at ee
        simpa [s,i,show tag%3+block*3=3*block+tag%3 by omega] using ee
      have hi : i ≤ bound := by
        have hh := count_le_body (fields g)
        have hl := List.getElem?_eq_some_iff.mp hx |>.1
        have := h.bodyBound
        omega
      have e₂ := run_lookupField s (fields g) i x bound hx
        (by simp [s,h11]) (by simp [s]) (by simp [s,h20]) (by simp [s,h21])
        (by simp [s,h22]) (by simp [s,h23]) h.bodyBound hi
      have eo : set t 18 [] = set (set r 16 []) 19 (Unary x) := by
        funext j
        by_cases hj : j = 18 <;> by_cases hk : j = 19 <;> simp_all [t,s,StackMachine.set]
      have e₃ := run_clear t 18
      rw [eo,show t 18 = Unary i by simp [t,s],List.length_replicate] at e₃
      rw [show s 19 = r 19 by simp [s]] at e₂
      have e₀ : Run (compare args![16,13,24,30,31]) r false r (8*min block g.length+8) := by
        simpa [show ¬ g.length ≤ block by omega] using e
      have en := e₀.onFalse (a := normDummy (tag%3)) (e₁.then (e₂.then e₃))
      have eq : numericLabel g bound block tag = x := by
        have ht' := Nat.mod_eq_of_lt htag
        have hx' := congrArg (fun v : Option Nat => v.getD 0) hx
        simpa [numericLabel,htag,hbl,x,ht'] using hx' 
      rw [eq]
      simp only [normCase,ite_eq_left htag]
      refine (show Run _ _ _ _ _ by simpa only [normOrig] using en).weaken ?_
      have hmin := Nat.min_le_left block g.length
      have hm := Nat.mul_le_mul_right (3*bound+7) (show i ≤ bound+1 by omega)
      rw [h18,List.length_nil]
      omega
    · have hEq : block = g.length := by omega
      have e₀ : Run (compare args![16,13,24,30,31]) r true r (8*min block g.length+8) := by
        simpa [hEq] using e
      let s := set r 16 []
      let t := set s 19 (Unary (tag%3))
      have e₁ : Run (clear 16) r true s (block+2) := by simpa [s,hb] using run_clear r 16
      have e₂ : Run (write 19 (Unary (tag%3))) s true t ((r 19).length+tag%3+3) := by
        simpa [s,t] using run_write s 19 (Unary (tag%3))
      have e₃ := run_normAddBound t (bound+1) (tag%3) (by simp [t,s,h8])
        (by simp [t,s,h18]) (by simp [t]) (by simp [t,s,h23])
      have en := e₀.onTrue (b := normOrig (tag%3)) (e₁.then (e₂.then e₃))
      simp only [normCase,ite_eq_left htag,numericLabel,ite_eq_right hbl]
      refine (show Run _ _ _ _ _ by simpa [s,t,normDummy] using en).weaken ?_
      have := Nat.min_le_left block g.length
      omega
  · let s := set (set r 16 []) 19 (Unary (3+tag%3+block*3))
    have e₁ : Run (affine args![17,16,19,24,25] 3 (3+tag%3)) r true s
        ((r 19).length+block*30+6+(3+tag%3)+10) := by
      exact run_affine args![17,16,19,24,25] r block 3 (3+tag%3) hb h17 h24 h25
    have e₂ := run_normAddBound s (bound+1) (3+tag%3+block*3) (by simp [s,h8])
      (by simp [s,h18]) (by simp [s]) (by simp [s,h23])
    simp only [normCase,ite_eq_right htag,numericLabel]
    have e := e₁.then e₂
    have hyp : bound+1+(3+tag%3+block*3) = bound+1+3+3*block+tag%3 := by omega
    refine (show Run _ _ _ _ _ by simpa [s,hyp,normPrime] using e).weaken ?_
    omega

end Foucaud45946.PositiveMachine
