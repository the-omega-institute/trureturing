/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveEmission
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Emission for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveAddressBlocks

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

namespace Foucaud45946.PositiveMachine
open Complexity
open Complexity.StackMachine (set)
open GraphDomination45946.MachinePadding (Unary cellsFrom)
open Block

def emissionState (r : State) (index count : Nat) (acc : Word) : State :=
  set (set (set r 6 (Unary index)) 10 (Unary count)) 12 acc

def emitOne (cell : Block) : Block :=
  choose cell (push 12 true) (push 12 false) >>>₂ push 6 true

def emitCells (cell : Block) : Block := counter 10 (emitOne cell)

theorem run_emitOne (cell : Block) (r : State) (index count : Nat) (acc : Word)
    (b : Bool) (cost : Nat) (e : Run cell (emissionState r index count acc) b
      (emissionState r index count acc) cost) :
    Run (emitOne cell) (emissionState r index count acc) true
      (emissionState r (index+1) count (b::acc)) (cost+4) := by
  let s := emissionState r index count acc
  let t := emissionState r index count (b::acc)
  have h : set s 12 (b :: s 12) = t := by simp [s,t,emissionState]
  have pushBit : Run (push 12 b) s true t 2 := by simpa only [h] using run_push s 12 b
  have e₁ : Run (choose cell (push 12 true) (push 12 false)) s true t (cost+2) := by
    cases b
    · exact e.onFalse pushBit
    · exact e.onTrue pushBit
  have he : set t 6 (true :: t 6) = emissionState r (index+1) count (b::acc) := by
    funext j
    by_cases h₆ : j = 6 <;> by_cases h₁₀ : j = 10 <;> by_cases h₁₂ : j = 12 <;>
      simp_all [t,emissionState,StackMachine.set,List.replicate_succ]
  have e₂ := run_push t 6 true
  rw [he] at e₂
  exact (e₁.then e₂).weaken (by omega)

theorem cellsFrom_succ (bit : Nat → Bool) (index count : Nat) :
    cellsFrom bit index (count+1) = bit index :: cellsFrom bit (index+1) count := by
  rw [cellsFrom,List.ofFn_succ]
  simp [cellsFrom,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem run_emitCells (cell : Block) (r : State) (bit : Nat → Bool)
    (index count cost : Nat) (acc : Word)
    (hr : ∀ i f a, index ≤ i → i < index+count →
      Run cell (emissionState r i f a) (bit i) (emissionState r i f a) cost) :
    Run (emitCells cell) (emissionState r index count acc) true
      (emissionState r (index+count) 0 ((cellsFrom bit index count).reverse++acc))
      (count*(cost+5)+2) := by
  induction count generalizing index acc with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero,cellsFrom,List.ofFn_zero,
      List.reverse_nil,List.nil_append]
    exact run_counter_done 10 (emitOne cell) _ rfl
  | succ count ih =>
    let s := emissionState r index (count+1) acc
    have hs : s 10 = true :: Unary count := List.replicate_succ
    have hpop : set s 10 (Unary count) = emissionState r index count acc := by
      funext j
      by_cases h₁₀ : j = 10 <;> by_cases h₁₂ : j = 12 <;>
        simp_all [s,emissionState,StackMachine.set]
    have e := run_emitOne cell r index count acc (bit index) cost
      (hr index count acc (by omega) (by omega))
    rw [← hpop] at e
    have f := ih (index+1) (bit index::acc)
      (fun i f a hi hl => hr i f a (by omega) (by omega))
    have en := e.counter_next hs f
    simp only [cellsFrom_succ,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show index+(count+1) = index+1+count by omega]
    exact en.weaken (by rw [Nat.succ_mul]; omega)

def finishEmission : Block :=
  clear 0 >>>₂ transfer 12 0 >>>₂ push 0 false >>>₂ transfer 7 0

theorem run_finishEmission (r : State) (p : Nat) (data : Word)
    (hp : r 7 = Unary p) (hd : r 12 = data.reverse) :
    ∃ out, Run finishEmission r true out ((r 0).length+2*data.length+2*p+8) ∧
      out 0 = Unary p ++ false :: data := by
  let a := set r 0 []
  let b := set (set a 12 []) 0 data
  let c := set b 0 (false::data)
  let d := set (set c 7 []) 0 (Unary p ++ false::data)
  have e₁ : Run (clear 0) r true a ((r 0).length+2) := run_clear r 0
  have e₂ : Run (transfer 12 0) a true b (2*data.length+2) := by
    simpa [a,b,hd] using run_transfer a 12 0 (by decide)
  have e₃ : Run (push 0 false) b true c 2 := by simpa [b,c] using run_push b 0 false
  have e₄ : Run (transfer 7 0) c true d (2*p+2) := by
    simpa [a,b,c,d,hp,List.reverse_replicate] using run_transfer c 7 0 (by decide)
  exact ⟨d,(e₁.then (e₂.then (e₃.then e₄))).weaken (by omega),by simp [d]⟩

end Foucaud45946.PositiveMachine
