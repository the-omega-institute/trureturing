/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveAddressBlocks
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Address Blocks for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveBlocks

set_option autoImplicit false

namespace Foucaud45946.PositiveMachine
open Complexity
open Complexity.StackMachine (set)
open GraphDomination45946.MachinePadding (Unary)
open Block

macro "args!" "[" a:term "," b:term "," c:term "," d:term "," e:term "]" : term =>
  `((⟨![$a,$b,$c,$d,$e], by decide⟩ : Fin 5 ↪ Fin 32))

theorem operand_ne (a : Fin 5 ↪ Fin 32) {i j : Fin 15} (h : i ≠ j) :
    operands a i ≠ operands a j := fun he => h (operands_inj a he)

def constantDiv (a : Fin 5 ↪ Fin 32) (k : Nat) : Block :=
  write (operands a 1) (Unary k) >>>₂ clear (operands a 2) >>>₂
    divide a >>>₂ clear (operands a 1)

theorem run_constantDiv (a : Fin 5 ↪ Fin 32) (r : State) (n k : Nat)
    (hn : r (operands a 0) = Unary n) (hc : r (operands a 1) = [])
    (hq : r (operands a 2) = []) (hs : r (operands a 3) = []) (hp : 0 < k) :
    Run (constantDiv a k) r true
      (set (set r (operands a 0) (Unary (n%k))) (operands a 2) (Unary (n/k)))
      ((n/k+1)*(8*k+10)+2*k+7) := by
  let p := operands a
  change r (p 1) = [] at hc
  change r (p 2) = [] at hq
  have h01 : p 0 ≠ p 1 := operand_ne a (by decide)
  have h02 : p 0 ≠ p 2 := operand_ne a (by decide)
  have h12 : p 1 ≠ p 2 := operand_ne a (by decide)
  have h31 : p 3 ≠ p 1 := operand_ne a (by decide)
  have h21 : p 2 ≠ p 1 := Ne.symm h12
  let s := set r (p 1) (Unary k)
  let t := set (set s (p 0) (Unary (n%k))) (p 2) (Unary (n/k))
  have e₁ : Run (write (p 1) (Unary k)) r true s (k+3) := by
    simpa [s,hc] using run_write r (p 1) (Unary k)
  have ez : s (p 2) = [] := by simp [s,h21,hq]
  have e₂ : Run (clear (p 2)) s true s 2 := by
    have es : set s (p 2) [] = s := by rw [← ez, StackWords.set_unchanged]
    simpa only [es,ez,List.length_nil,Nat.zero_add] using run_clear s (p 2)
  have e₃ : Run (divide a) s true t ((n/k+1)*(8*k+10)) := by
    simpa [t] using run_divide a s n k 0 hp
      (by simp [s,p,h01,hn]) (by simp [s,p])
      (by exact ez) (by simp [s,p,h31,hs])
  have eo : set t (p 1) [] = set (set r (p 0) (Unary (n%k))) (p 2) (Unary (n/k)) := by
    funext j
    by_cases h1 : j = p 1
    · simp [h1,Ne.symm h01,h12,hc]
    · simp [t,s,h1,StackMachine.set]
  have e₄ : Run (clear (p 1)) t true
      (set (set r (p 0) (Unary (n%k))) (p 2) (Unary (n/k))) (k+2) := by
    simpa [eo,show t (p 1) = Unary k by simp [t,s,h12,Ne.symm h01]] using run_clear t (p 1)
  exact (e₁.then (e₂.then (e₃.then e₄))).weaken (by omega)

def affine (a : Fin 5 ↪ Fin 32) (scale offset : Nat) : Block :=
  write (operands a 0) (Unary scale) >>>₂ write (operands a 2) (Unary offset) >>>₂
    multiplyAdd a >>>₂ clear (operands a 0)

theorem run_affine (a : Fin 5 ↪ Fin 32) (r : State) (n k c : Nat)
    (h : r (operands a 1) = Unary n) (hbase : r (operands a 0) = [])
    (h3 : r (operands a 3) = []) (h4 : r (operands a 4) = []) :
    Run (affine a k c) r true
      (set (set r (operands a 1) []) (operands a 2) (Unary (c+n*k)))
      ((r (operands a 2)).length+n*(7*k+9)+2*k+c+10) := by
  let p := operands a
  change r (p 0) = [] at hbase
  change Run _ _ _ _ ((r (p 2)).length+n*(7*k+9)+2*k+c+10)
  have h01 : p 0 ≠ p 1 := operand_ne a (by decide)
  have h02 : p 0 ≠ p 2 := operand_ne a (by decide)
  have h10 : p 1 ≠ p 0 := Ne.symm h01
  have h12 : p 1 ≠ p 2 := operand_ne a (by decide)
  have h20 : p 2 ≠ p 0 := Ne.symm h02
  have h30 : p 3 ≠ p 0 := operand_ne a (by decide)
  have h32 : p 3 ≠ p 2 := operand_ne a (by decide)
  have h40 : p 4 ≠ p 0 := operand_ne a (by decide)
  have h42 : p 4 ≠ p 2 := operand_ne a (by decide)
  let s := set r (p 0) (Unary k)
  let t := set s (p 2) (Unary c)
  let u := set (set t (p 1) []) (p 2) (Unary (c+n*k))
  have e₁ : Run (write (p 0) (Unary k)) r true s (k+3) := by
    simpa [s,hbase] using run_write r (p 0) (Unary k)
  have e₂ : Run (write (p 2) (Unary c)) s true t ((r (p 2)).length+c+3) := by
    simpa [t,s,h20] using run_write s (p 2) (Unary c)
  have pr : t (p 0) = Unary k := by simp [t,s,h02]
  have e₃ := run_multiplyAdd a t c n k (by simp [t,p]) (by simp [t,s,p,h12,h10,h])
    pr (by simp [t,s,p,h32,h30,h3]) (by simp [t,s,p,h42,h40,h4])
  have eo : set u (p 0) [] = set (set r (p 1) []) (p 2) (Unary (c+n*k)) := by
    funext j
    by_cases hj : j = p 0
    · simp [hj,h01,h02,hbase]
    · by_cases hj₂ : j = p 2 <;> by_cases hj₁ : j = p 1 <;> simp [u,t,s,hj,hj₂,hj₁,h20,h10,h12,StackMachine.set]
  have e₄ := run_clear u (p 0)
  rw [eo, show u (p 0) = Unary k by simp [u,t,s,h01,h02], List.length_replicate] at e₄
  exact (e₁.then (e₂.then (e₃.then e₄))).weaken (by omega)

/-- Select a fixed instruction sequence by a unary index. The dispatch uses a
single branch per value and consumes the index. -/
def dispatch (j : Reg) : List Block → Block
  | [] => halt false
  | p :: ps => choose (empty j) p (drop j >>>₂ dispatch j ps)

theorem run_dispatch (j : Reg) (ps : List Block) (r s : State) (index cost : Nat)
    (p : Block) (hi : ps[index]? = some p) (hr : r j = Unary index) (b : Bool)
    (e : Run p (set r j []) b s cost) :
    Run (dispatch j ps) r b s (4*index+2+cost) := by
  induction ps generalizing r index with
  | nil => simp at hi
  | cons q qs ih =>
    cases index with
    | zero =>
      have he : r j = [] := hr
      have ee : Run (empty j) r true r 2 := by simpa [he] using run_empty r j
      have eq : q = p := by simpa using hi
      subst q
      simp only [← he, StackWords.set_unchanged] at e
      simpa [dispatch] using ee.onTrue (b := drop j >>>₂ dispatch j qs) e
    | succ i =>
      let t := set r j (Unary i)
      have ee : Run (empty j) r false r 2 := by simpa [hr,List.replicate_succ] using run_empty r j
      have ed : Run (drop j) r true t 2 := by
        simpa [hr,t,List.replicate_succ] using run_drop r j
      have et : set t j [] = set r j [] := by simp [t]
      have er := ih t i (by simpa using hi) (by simp [t]) (by rwa [et])
      simpa [dispatch,show 2+(2+(4*i+2+cost)) = 4*(i+1)+2+cost by omega] using
        ee.onFalse (a := q) (ed.then er)

def equalTest (a rev : Fin 5 ↪ Fin 32) : Block :=
  choose (compare a) (compare rev) (halt false)

theorem run_equalTest (a rev : Fin 5 ↪ Fin 32) (r : State) (x y : Nat)
    (hx : r (operands a 0) = Unary x) (hy : r (operands a 1) = Unary y)
    (hs : r (operands a 2) = []) (hr0 : operands rev 0 = operands a 1)
    (hr1 : operands rev 1 = operands a 0) (hr2 : operands rev 2 = operands a 2) :
    Run (equalTest a rev) r (decide (x = y)) r (16 * min x y + 17) := by
  have e := run_compare a r x y hx hy hs
  by_cases h : y ≤ x
  · rw [decide_eq_true h] at e
    have f := run_compare rev r y x (by rwa [hr0]) (by rwa [hr1]) (by rwa [hr2])
    by_cases h' : x ≤ y
    · have he := Nat.le_antisymm h' h
      rw [decide_eq_true h',Nat.min_comm y x] at f
      rw [decide_eq_true he]
      exact (e.onTrue (b := halt false) f).weaken (by omega)
    · have he : x ≠ y := by omega
      rw [decide_eq_false h',Nat.min_comm y x] at f
      rw [decide_eq_false he]
      exact (e.onTrue (b := halt false) f).weaken (by omega)
  · rw [decide_eq_false h] at e
    have he : x ≠ y := by omega
    unfold equalTest
    rw [decide_eq_false he]
    exact (e.onFalse (a := compare rev) (run_halt r false)).weaken (by omega)

def notTest (p : Block) := choose p (halt false) (halt true)

theorem run_notTest {p : Block} {r : State} {b : Bool} {c : Nat} (h : Run p r b r c) :
    Run (notTest p) r (!b) r (c+1) := by
  cases b
  · exact h.onFalse (a := halt false) (run_halt r true)
  · exact h.onTrue (b := halt true) (run_halt r false)

end Foucaud45946.PositiveMachine
