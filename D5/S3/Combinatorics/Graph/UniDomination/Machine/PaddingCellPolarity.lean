/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/PaddingCellPolarity
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Padding Cell Polarity for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingCellArithmetic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace GraphDomination45946.MachinePadding
open Complexity StackProgram CellBlock
open Complexity.StackMachine (set)

theorem run_divmod_linear (x y z s : CellReg) (hxy : x ≠ y) (hxz : x ≠ z) (hxs : x ≠ s)
    (hyz : y ≠ z) (hys : y ≠ s) (hzs : z ≠ s)
    (r : CellRegisters) (a b c : Nat) (hb : 0 < b)
    (hx : r x = Unary a) (hy : r y = Unary b) (hz : r z = Unary c) (hs : r s = []) :
    Run (divmod x y z s) r true (set (set r x (Unary (a%b))) z (Unary (c+a/b)))
      (18*a+8*b+10) := by
  apply (run_divmod x y z s hxy hxz hxs hyz hys hzs r a b c hb hx hy hz hs).weaken
  have h₁ := Nat.div_mul_le_self a b
  have h₂ := Nat.div_le_self a b
  calc
    _ = 8*(a/b*b)+10*(a/b)+8*b+10 := by ring
    _ ≤ _ := by omega

private def writeSmall (j : CellReg) (b : Bool) : CellBlock :=
  clear j >>>₁ (if b then inc j else CellBlock.halt true)

private theorem run_writeSmall (j : CellReg) (r : CellRegisters) (a : Nat)
    (hr : r j = Unary a) (b : Bool) :
    Run (writeSmall j b) r true (set r j (Unary b.toNat)) (a+4) := by
  cases b
  · simpa [writeSmall,hr] using
      ((run_clear j r).then (run_halt true (set r j []))).weaken
        (show (r j).length+2+1 ≤ a+4 by simp [hr])
  · simpa [writeSmall,hr] using
      (run_clear j r).then (run_inc j (set r j []) 0 (by simp))

private def gridCoord (j : CellReg) (k : Fin 3) : CellBlock :=
  if k = 0 then writeSmall j true
  else divmod j 14 8 9 >>>₁
    (if k = 1 then clear j >>>₁ transfer 8 j else clear 8)

private def otherCoord (j : CellReg) (k : Fin 3) : CellBlock :=
  choose (compareSub true j 14 9) (writeSmall j (k = 2))
    (if k = 2 then CellBlock.halt true else writeSmall j (k = 1))

/-- Read one coordinate of the chart at the unary point index in src.
Registers 2 and 14 cache the square and the order of the polarity field. -/
def cellCoord (src dst : CellReg) (k : Fin 3) : CellBlock :=
  copy src dst 9 >>>₁
  choose (compareSub true dst 2 9) (otherCoord dst k) (gridCoord dst k)

private theorem run_gridCoord (j : CellReg) (hj₁₄ : j ≠ 14) (hj₈ : j ≠ 8) (hj₉ : j ≠ 9)
    (r : CellRegisters) (a q : Nat) (hq : 0 < q)
    (ha : r j = Unary a) (hq' : r 14 = Unary q) (h₈ : r 8 = []) (h₉ : r 9 = [])
    (k : Fin 3) :
    Run (gridCoord j k) r true
      (set r j (Unary (![1,a/q,a%q] k))) (24*a+8*q+16) := by
  fin_cases k
  · simpa [gridCoord] using (run_writeSmall j r a ha true).weaken
      (show a+4 ≤ 24*a+8*q+16 by omega)
  · let s := set (set r j (Unary (a%q))) 8 (Unary (a/q))
    have hd : Run (divmod j 14 8 9) r true s (18*a+8*q+10) := by
      simpa [s] using run_divmod_linear j 14 8 9 hj₁₄ hj₈ hj₉
        (by decide) (by decide) (by decide) r a q 0 hq ha hq' h₈ h₉
    have hc : Run (clear j) s true (set s j []) (a%q+2) := by
      simpa [s,hj₈] using run_clear j s
    have ht := run_add 8 j (Ne.symm hj₈) (set s j []) (a/q) 0
      (by simp [s,Ne.symm hj₈]) (by simp)
    have ho : set (set (set s j []) 8 []) j (Unary (a/q+0)) = set r j (Unary (a/q)) := by
      funext u
      by_cases hu : u = j
      · subst u; simp
      · by_cases h : u = 8
        · subst u; simp [hu,h₈]
        · simp [s,hu,h]
    rw [ho] at ht
    have hmod := Nat.mod_le a q
    have hdiv := Nat.div_le_self a q
    simpa [gridCoord] using (hd.then (hc.then ht)).weaken
      (show _ ≤ 24*a+8*q+16 by omega)
  · let s := set (set r j (Unary (a%q))) 8 (Unary (a/q))
    have hd : Run (divmod j 14 8 9) r true s (18*a+8*q+10) := by
      simpa [s] using run_divmod_linear j 14 8 9 hj₁₄ hj₈ hj₉
        (by decide) (by decide) (by decide) r a q 0 hq ha hq' h₈ h₉
    have ho : set s 8 [] = set r j (Unary (a%q)) := by
      simp [s, set_comm hj₈, ← h₈]
    have hc : Run (clear 8) s true (set r j (Unary (a%q))) (a/q+2) := by
      simpa [s,ho] using (show Run (clear 8) s true (set s 8 []) ((s 8).length+2) from run_clear 8 s)
    have hdiv := Nat.div_le_self a q
    simpa [gridCoord] using (hd.then hc).weaken
      (show _ ≤ 24*a+8*q+16 by omega)

private theorem run_otherCoord (j : CellReg) (hj₁₄ : j ≠ 14) (hj₉ : j ≠ 9)
    (r : CellRegisters) (a q : Nat) (ha : r j = Unary a) (hq' : r 14 = Unary q)
    (h₉ : r 9 = []) (k : Fin 3) :
    Run (otherCoord j k) r true (set r j (Unary
      (if a < q then ![0,1,a] k else ![0,0,1] k))) (10*a+12) := by
  have h := run_compareSub true j 14 9 hj₁₄ hj₉ (by decide) r a q ha hq' h₉
  have hm := Nat.min_le_left a q
  by_cases hlt : a < q
  · have hn : ¬q ≤ a := by omega
    have ht : Run (compareSub true j 14 9) r false r (8*min a q+8) := by
      simpa [hn] using h
    fin_cases k
    · simpa [otherCoord,hlt] using (ht.onFalse (yes := writeSmall j false)
        (run_writeSmall j r a ha false)).weaken (show _ ≤ 10*a+12 by omega)
    · simpa [otherCoord,hlt] using (ht.onFalse (yes := writeSmall j false)
        (run_writeSmall j r a ha true)).weaken (show _ ≤ 10*a+12 by omega)
    · simpa [otherCoord,hlt,← ha] using (ht.onFalse (yes := writeSmall j true)
        (run_halt true r)).weaken (show _ ≤ 10*a+12 by omega)
  · have hy : q ≤ a := by omega
    let s := set r j (Unary (a-q))
    have ht : Run (compareSub true j 14 9) r true s (8*min a q+8) := by
      simpa [hy,s] using h
    fin_cases k
    · simpa [otherCoord,hlt,s] using
        (ht.onTrue (no := writeSmall j false) (run_writeSmall j s (a-q) (by simp [s]) false)).weaken
          (show _ ≤ 10*a+12 by omega)
    · simpa [otherCoord,hlt,s] using
        (ht.onTrue (no := writeSmall j true) (run_writeSmall j s (a-q) (by simp [s]) false)).weaken
          (show _ ≤ 10*a+12 by omega)
    · simpa [otherCoord,hlt,s] using
        (ht.onTrue (no := CellBlock.halt true) (run_writeSmall j s (a-q) (by simp [s]) true)).weaken
          (show _ ≤ 10*a+12 by omega)

theorem run_cellCoord (src dst : CellReg) (hsd : src ≠ dst) (hs₉ : src ≠ 9)
    (hd₂ : dst ≠ 2) (hd₈ : dst ≠ 8) (hd₉ : dst ≠ 9) (hd₁₄ : dst ≠ 14)
    (r : CellRegisters) (a q : Nat) (hq : 0 < q)
    (ha : r src = Unary a) (hq' : r 14 = Unary q) (h₂ : r 2 = Unary (q*q))
    (hd : r dst = []) (h₈ : r 8 = []) (h₉ : r 9 = []) (k : Fin 3) :
    Run (cellCoord src dst k) r true (set r dst (Unary (pointCoordsAt q a k)))
      (40*(a+q+1)) := by
  let s := set r dst (Unary a)
  have hc : Run (copy src dst 9) r true s (5*a+6) := by
    simpa [ha,hd,s] using run_copy src dst 9 hsd hs₉ hd₉ r h₉
  have hsq : s 2 = Unary (q*q) := by simpa [s,Ne.symm hd₂] using h₂
  have hz : s 9 = [] := by simpa [s,Ne.symm hd₉] using h₉
  have ht := run_compareSub true dst 2 9 hd₂ hd₉ (by decide) s a (q*q) (by simp [s]) hsq hz
  have hm := Nat.min_le_left a (q*q)
  by_cases h : a < q*q
  · have hn : ¬q*q ≤ a := by omega
    have htest : Run (compareSub true dst 2 9) s false s (8*min a (q*q)+8) := by simpa [hn] using ht
    have he := run_gridCoord dst hd₁₄ hd₈ hd₉ s a q hq (by simp [s])
      (by simpa [s,Ne.symm hd₁₄] using hq') (by simpa [s,Ne.symm hd₈] using h₈) hz k
    have hh := hc.then (htest.onFalse (yes := otherCoord dst k) he)
    simpa [cellCoord,pointCoordsAt,h,s] using hh.weaken (show _ ≤ 40*(a+q+1) by omega)
  · have hp : q*q ≤ a := by omega
    let u := set s dst (Unary (a-q*q))
    have htest : Run (compareSub true dst 2 9) s true u (8*min a (q*q)+8) := by simpa [hp,u] using ht
    have he := run_otherCoord dst hd₁₄ hd₉ u (a-q*q) q (by simp [u])
      (by simpa [u,s,Ne.symm hd₁₄] using hq') (by simpa [u,s,Ne.symm hd₉] using h₉) k
    have hh := hc.then (htest.onTrue (no := gridCoord dst k) he)
    have hchart : (a-q*q < q) ↔ a < q*q+q := by omega
    by_cases hb : a < q*q+q <;>
      simpa [cellCoord,pointCoordsAt,h,hchart,hb,u,s] using hh.weaken (show _ ≤ 40*(a+q+1) by omega)

/-- Add one of the three products, consuming its two temporary coordinates. -/
def dotTerm (k : Fin 3) : CellBlock :=
  cellCoord 1 4 k >>>₁ cellCoord 0 5 k >>>₁ mulAdd 5 4 3 8 9 >>>₁ clear 5

theorem run_dotTerm (r : CellRegisters) (a b q v B : Nat) (hq : 0 < q)
    (ha : r 1 = Unary a) (hb : r 0 = Unary b) (hq' : r 14 = Unary q)
    (h₂ : r 2 = Unary (q*q)) (h₃ : r 3 = Unary v)
    (h₄ : r 4 = []) (h₅ : r 5 = []) (h₈ : r 8 = []) (h₉ : r 9 = [])
    (hA : a ≤ B) (hB : b ≤ B) (hQ : q+1 ≤ B) (hSq : (q+1)^2 ≤ B) (k : Fin 3) :
    Run (dotTerm k) r true
      (set r 3 (Unary (v+pointCoordsAt q a k * pointCoordsAt q b k))) (200*(B+1)) := by
  let x := pointCoordsAt q a k
  let y := pointCoordsAt q b k
  let s := set r 4 (Unary x)
  let u := set s 5 (Unary y)
  let w := set (set u 4 []) 3 (Unary (v+x*y))
  have e₁ : Run (cellCoord 1 4 k) r true s (40*(a+q+1)) :=
    run_cellCoord 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      r a q hq ha hq' h₂ h₄ h₈ h₉ k
  have e₂ : Run (cellCoord 0 5 k) s true u (40*(b+q+1)) :=
    run_cellCoord 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s b q hq (by simpa [s] using hb) (by simpa [s] using hq') (by simpa [s] using h₂)
      (by simpa [s] using h₅) (by simpa [s] using h₈) (by simpa [s] using h₉) k
  have e₃ : Run (mulAdd 5 4 3 8 9) u true w (x*(7*y+9)+2) :=
    run_mulAdd 5 4 3 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      u x y v (by simp [u,s]) (by simp [u]) (by simpa [u,s] using h₃)
      (by simpa [u,s] using h₈) (by simpa [u,s] using h₉)
  have ho : set w 5 [] = set r 3 (Unary (v+x*y)) := by
    funext j
    fin_cases j <;> simp [w,u,s,h₄,h₅]
  have e₄ : Run (clear 5) w true (set r 3 (Unary (v+x*y))) (y+2) := by
    have hw : w 5 = Unary y := by simp [w,u]
    simpa only [ho,hw,List.length_replicate] using run_clear 5 w
  have hx : x ≤ q+1 := pointCoordsAt_le q a k
  have hy : y ≤ q+1 := pointCoordsAt_le q b k
  have hxy : x*y ≤ B := (Nat.mul_le_mul hx hy).trans (by simpa [pow_two] using hSq)
  have hmul : x*(7*y+9) = 7*(x*y)+9*x := by ring
  exact (e₁.then (e₂.then (e₃.then e₄))).weaken (by rw [hmul]; omega)

def dotCounter : CellBlock := dotTerm 0 >>>₁ dotTerm 1 >>>₁ dotTerm 2

theorem run_dotCounter (r : CellRegisters) (a b q B : Nat) (hq : 0 < q)
    (ha : r 1 = Unary a) (hb : r 0 = Unary b) (hq' : r 14 = Unary q)
    (h₂ : r 2 = Unary (q*q)) (h₃ : r 3 = [])
    (h₄ : r 4 = []) (h₅ : r 5 = []) (h₈ : r 8 = []) (h₉ : r 9 = [])
    (hA : a ≤ B) (hB : b ≤ B) (hQ : q+1 ≤ B) (hSq : (q+1)^2 ≤ B) :
    Run dotCounter r true (set r 3 (Unary (pointDotAt q a b))) (600*(B+1)) := by
  let v₀ := pointCoordsAt q a 0 * pointCoordsAt q b 0
  let v₁ := v₀ + pointCoordsAt q a 1 * pointCoordsAt q b 1
  let r₀ := set r 3 (Unary v₀)
  let r₁ := set r 3 (Unary v₁)
  have e₀ : Run (dotTerm 0) r true r₀ (200*(B+1)) := by
    simpa only [r₀,v₀,Nat.zero_add] using run_dotTerm r a b q 0 B hq ha hb hq' h₂ h₃ h₄ h₅ h₈ h₉ hA hB hQ hSq 0
  have e₁ : Run (dotTerm 1) r₀ true r₁ (200*(B+1)) := by
    simpa [r₀,r₁,v₁] using run_dotTerm r₀ a b q v₀ B hq
      (by simpa [r₀] using ha) (by simpa [r₀] using hb) (by simpa [r₀] using hq')
      (by simpa [r₀] using h₂) (by simp [r₀]) (by simpa [r₀] using h₄)
      (by simpa [r₀] using h₅) (by simpa [r₀] using h₈) (by simpa [r₀] using h₉)
      hA hB hQ hSq 1
  have e₂ : Run (dotTerm 2) r₁ true (set r 3 (Unary (pointDotAt q a b))) (200*(B+1)) := by
    simpa [r₁,v₁,v₀,pointDotAt] using run_dotTerm r₁ a b q v₁ B hq
      (by simpa [r₁] using ha) (by simpa [r₁] using hb) (by simpa [r₁] using hq')
      (by simpa [r₁] using h₂) (by simp [r₁]) (by simpa [r₁] using h₄)
      (by simpa [r₁] using h₅) (by simpa [r₁] using h₈) (by simpa [r₁] using h₉)
      hA hB hQ hSq 2
  exact (e₀.then (e₁.then e₂)).weaken (by omega)

end GraphDomination45946.MachinePadding
