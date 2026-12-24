/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveCellPrimitives
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Cell Primitives for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveAddresses

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

namespace Foucaud45946.PositiveMachine
open Complexity
open Complexity.StackMachine (set)
open GraphDomination45946.MachinePadding (Unary)
open Block

def afterTest (test cleanup : Block) : Block :=
  choose test (cleanup >>>₂ halt true) (cleanup >>>₂ halt false)

theorem run_afterTest {test cleanup : Block} {r s t : State} {b : Bool} {cost extra : Nat}
    (e : Run test r b s cost) (g : Run cleanup s true t extra) :
    Run (afterTest test cleanup) r b t (cost+(extra+1)) := by
  cases b
  · exact e.onFalse (g.then (run_halt t false))
  · exact e.onTrue (g.then (run_halt t true))

def either (a b : Block) := choose a (halt true) b

theorem run_either {a b : Block} {r : State} {u v : Bool} {cost extra : Nat}
    (h : Run a r u r cost) (g : Run b r v r extra) :
    Run (either a b) r (u || v) r (cost+extra+1) := by
  cases u
  · exact (h.onFalse (a := halt true) g).weaken (by omega)
  · exact (h.onTrue (b := b) (run_halt r true)).weaken (by omega)

def equalRow : Block := equalTest args![26,31,24,29,30] args![31,26,24,29,30]

theorem run_equalRow (r : State) (i j : Nat) (hi : r 26 = Unary i) (hj : r 31 = Unary j)
    (hs : r 24 = []) :
    Run equalRow r (decide (i=j)) r (16*min i j+17) :=
  run_equalTest args![26,31,24,29,30] args![31,26,24,29,30] r i j hi hj hs rfl rfl rfl

def localRow (offset : Nat) : Block :=
  copy 28 29 23 >>>₂ affine args![17,29,31,24,25] 42 offset >>>₂
    afterTest equalRow (clear 31)

theorem run_localRow (r : State) (i block offset bound : Nat)
    (hi : r 26 = Unary i) (hb : r 28 = Unary block) (h29 : r 29 = []) (h31 : r 31 = [])
    (h17 : r 17 = []) (h23 : r 23 = []) (h24 : r 24 = []) (h25 : r 25 = [])
    (hbl : block ≤ 5*(bound+1)) (ho : offset < 42) :
    Run (localRow offset) r (decide (i = 42*block+offset)) r (6000*(bound+1)) := by
  let s := set r 29 (Unary block)
  let t := set r 31 (Unary (42*block+offset))
  have e₁ : Run (copy 28 29 23) r true s (5*block+6) := by
    simpa [s,hb,h29] using run_copy r 28 29 23 (by decide) (by decide) (by decide) h23
  have e₂ : Run (affine args![17,29,31,24,25] 42 offset) s true t
      (block*303+offset+94) := by
    have ea := run_affine args![17,29,31,24,25] s block 42 offset (by change s 29 = _; simp [s])
      (by change s 17 = _; simp [s,h17]) (by change s 24 = _; simp [s,h24])
      (by change s 25 = _; simp [s,h25])
    have h₁ : operands args![17,29,31,24,25] 1 = 29 := rfl
    have h₂ : operands args![17,29,31,24,25] 2 = 31 := rfl
    rw [h₁,h₂] at ea
    have ec : set s 29 [] = r := by simp [s,← h29]
    rw [ec] at ea
    simpa [t,s,h31,show offset+block*42=42*block+offset by omega,
      show block*(7*42+9)+2*42+offset+10=block*303+offset+94 by omega] using ea
  have e₃ := run_equalRow t i (42*block+offset) (by simp [t,hi]) (by simp [t]) (by simp [t,h24])
  have ex : set t 31 [] = r := by simp [t,← h31]
  have e₄ : Run (clear 31) t true r (42*block+offset+2) := by
    have e := run_clear t 31
    rw [ex] at e
    simpa [t] using e
  have em := Nat.min_le_right i (42*block+offset)
  exact (e₁.then (e₂.then (run_afterTest e₃ e₄))).weaken (by omega)

def splitCell : Block :=
  copy 6 27 23 >>>₂ divide args![27,9,26,24,25] >>>₂ constantDiv args![27,29,28,24,25] 42

def splitState (r : State) (i b t : Nat) : State :=
  set (set (set r 26 (Unary i)) 28 (Unary b)) 27 (Unary t)

theorem run_splitCell (r : State) (f width : Nat) (h6 : r 6 = Unary f)
    (h9 : r 9 = Unary width) (hpos : 0 < width)
    (h23 : r 23 = []) (h24 : r 24 = []) (h26 : r 26 = [])
    (h27 : r 27 = []) (h28 : r 28 = []) (h29 : r 29 = []) :
    Run splitCell r true (splitState r (f/width) ((f%width)/42) ((f%width)%42))
      (5*f+6+(f/width+1)*(8*width+10)+(f%width/42+1)*346+91) := by
  let a := set r 27 (Unary f)
  let b := set (set r 27 (Unary (f%width))) 26 (Unary (f/width))
  have e₁ : Run (copy 6 27 23) r true a (5*f+6) := by
    simpa [a,h6,h27] using run_copy r 6 27 23 (by decide) (by decide) (by decide) h23
  have e₂ := run_divide args![27,9,26,24,25] a f width 0 hpos (by change a 27 = _; simp [a])
    (by change a 9 = _; simp [a,h9]) (by change a 26 = _; simp [a,h26])
    (by change a 24 = _; simp [a,h24])
  have h₀ : operands args![27,9,26,24,25] 0 = 27 := rfl
  have h₂ : operands args![27,9,26,24,25] 2 = 26 := rfl
  rw [h₀,h₂,Nat.zero_add,show set a 27 (Unary (f%width)) =
    set r 27 (Unary (f%width)) by simp [a]] at e₂
  have e₃ := run_constantDiv args![27,29,28,24,25] b (f%width) 42
    (by change b 27 = _; simp [b]) (by change b 29 = _; simp [b,h29])
    (by change b 28 = _; simp [b,h28]) (by change b 24 = _; simp [b,h24]) (by decide)
  have h₀ : operands args![27,29,28,24,25] 0 = 27 := rfl
  have h₂ : operands args![27,29,28,24,25] 2 = 28 := rfl
  rw [h₀,h₂] at e₃
  have he : set (set b 27 (Unary ((f%width)%42))) 28 (Unary (f%width/42)) =
      splitState r (f/width) (f%width/42) ((f%width)%42) := by
    funext j
    by_cases h₂₆ : j = 26 <;> by_cases h₂₇ : j = 27 <;> by_cases h₂₈ : j = 28 <;>
      simp_all [b,splitState,StackMachine.set]
  rw [he] at e₃
  have e := e₁.then (e₂.then e₃)
  exact e.weaken (by omega)

end Foucaud45946.PositiveMachine
