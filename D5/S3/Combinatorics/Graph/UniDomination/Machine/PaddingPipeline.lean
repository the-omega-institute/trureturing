/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/PaddingPipeline
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Padding Pipeline for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingParametersMachine
import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingEmitMachine
import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingInput

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace GraphDomination45946.MachinePadding

open Complexity StackProgram
open Complexity.StackMachine (Registers set)

def prepareEmission :=
  seq (StackWords.copy (k := 14) 7 2 6) <|
  seq (StackFrame.lift arithmeticRegister (StackPower.power 1 2)) <|
  seq (StackWords.clear 10) <|
  seq (StackWords.transfer 3 10) (StackWords.clear 2)

def prepareEmissionEncoding :=
  StackWords.copyMapEncoding.sum <|
  (StackPower.encoding 1 2).sum <|
  Encoding.bool.sum ((Encoding.fin 3).sum Encoding.bool)

def prepareEmissionTime (n remaining : Nat) :=
  StackPower.time 1 2 n + 6*n + 2*n^2 + remaining + 12

theorem prepareEmissionTime_polynomial (order remaining : Nat → Nat)
    (ho : PolynomialBound order) (hr : PolynomialBound remaining) :
    PolynomialBound (fun i => prepareEmissionTime (order i) (remaining i)) :=
  (((((StackPower.polynomialBound_time 1 2).comp ho).add
    ((PolynomialBound.constant 6).mul ho)).add
    ((PolynomialBound.constant 2).mul (ho.pow 2))).add hr).add
    (PolynomialBound.constant 12)

theorem exec_prepareEmission (frame : Registers 14) (n weight index remaining : Nat)
    (hframe : frame 12 = []) :
    let r := scanRegisters frame n weight index remaining
    Exec prepareEmission prepareEmission.start r (prepareEmissionTime n remaining)
      (true, cellState r 0 (n*n) []) := by
  let r := scanRegisters frame n weight index remaining
  let s := set r 2 (Unary n)
  let u := set s 3 (Unary (n^2))
  let v := set u 10 []
  let w := set (set v 3 []) 10 (Unary (n^2))
  have h₁ : Exec (StackWords.copy (k := 14) 7 2 6) (.inl false) r (5*n+6) (true,s) := by
    simpa [r,scanRegisters,s] using
      StackWords.exec_copy (k := 14) 7 2 6 (by decide) (by decide) (by decide) r rfl
  have h₂ : Exec (StackFrame.lift arithmeticRegister (StackPower.power 1 2))
      (StackPower.power 1 2).start s (StackPower.time 1 2 n) (true,u) := by
    simpa only [Nat.one_mul] using exec_power_lift 1 2 n s rfl rfl rfl rfl rfl
  have h₃ := StackWords.exec_clear 10 u
  have h₄ := StackWords.exec_transfer (k := 14) 3 10 (by decide) v
  have hu : u 10 = Unary remaining := rfl
  have hv₃ : v 3 = Unary (n^2) := rfl
  have hv₁₀ : v 10 = [] := rfl
  rw [hu, List.length_replicate] at h₃
  rw [hv₃, hv₁₀, List.reverse_replicate, List.append_nil, List.length_replicate] at h₄
  change Exec _ _ _ _ (true,w) at h₄
  have h₅ := StackWords.exec_clear 2 w
  have hw : w 2 = Unary n := rfl
  rw [hw, List.length_replicate] at h₅
  have hout : set w 2 [] = cellState r 0 (n*n) [] := by
    funext j
    fin_cases j <;> simp [w,v,u,s,r,scanRegisters,cellState,hframe,pow_two]
  rw [hout] at h₅
  have h := exec_seq _ _ h₁ (exec_seq _ _ h₂ (exec_seq _ _ h₃ (exec_seq _ _ h₄ h₅)))
  have htime : 5*n+6 + (StackPower.time 1 2 n + (remaining+2 + (2*n^2+2 + (n+2)))) =
      prepareEmissionTime n remaining := by unfold prepareEmissionTime; omega
  rw [htime] at h
  exact h

def paddingFrame (m q : Nat) (data : Word) : Registers 14 :=
  fun j => if j = 11 then data else if j = 13 then Unary m else if j = 14 then Unary q else []

def crossingInput (d m : Nat) (data : Word) : Registers 14 :=
  let q := paddingPrime d m
  scanRegisters (paddingFrame m q data) (paddedOrder m q 0)
    (sourceCutoffNat m+q+2) 0 (8*q+1)

def emissionFrame (a d m : Nat) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4) (data : Word) : Registers 14 :=
  let q := paddingPrime d m
  let t := paddingIsolates a d m hd h₁ h₄
  scanRegisters (paddingFrame m q data) (paddedOrder m q t)
    (sourceCutoffNat m+q+2+t) t (8*q-t)

def crossingAndEmission {L : Type} (a d : Nat) (cell : Program 14 L) :=
  StackControl.choose (firstCrossingProgram a d)
    (StackControl.widenLeft (B := Sum _ _) (stop 14 false))
    (StackControl.widenRight (A := Unit) (seq prepareEmission (emitGraph cell)))

def crossingAndEmissionEncoding {L : Type} (a d : Nat) (enc : Encoding L) :=
  StackControl.chooseEncoding (scanEncoding (a^2) (d^2))
    (Encoding.unit.sum (prepareEmissionEncoding.sum (emitGraphEncoding enc)))

def crossingAndEmissionBound (a d m cost : Nat) :=
  let orderBound := paddingOrderCoefficient d * (m+1)
  crossingBound a d m +
    prepareEmissionTime orderBound (crossingSize d m) +
    emissionBound orderBound cost 0

theorem crossingAndEmissionBound_polynomial (a d : Nat) {cost : Nat → Nat}
    (hc : PolynomialBound cost) :
    PolynomialBound (fun m => crossingAndEmissionBound a d m (cost m)) := by
  have hlin := PolynomialBound.identity.add (PolynomialBound.constant 1)
  have ho := (PolynomialBound.constant (paddingOrderCoefficient d)).mul hlin
  have hs : PolynomialBound (crossingSize d) := (PolynomialBound.constant _).mul hlin
  exact ((crossingBound_polynomial a d).add (prepareEmissionTime_polynomial _ _ ho hs)).add
    (emissionBound_polynomial _ _ _ ho hc (PolynomialBound.constant 0))

private theorem prepareEmissionTime_mono {n n' r r' : Nat} (hn : n ≤ n') (hr : r ≤ r') :
    prepareEmissionTime n r ≤ prepareEmissionTime n' r' := by
  have h₁ := Nat.mul_le_mul_left 6 hn
  have h₂ := Nat.pow_le_pow_left hn 2
  have h₃ := Nat.mul_le_mul_left 2 h₂
  have ht₁ := Nat.mul_le_mul_left 11 hn
  have ht₂ := Nat.mul_le_mul hn (by omega : 11*n+9 ≤ 11*n'+9)
  simp [prepareEmissionTime, StackPower.time]
  omega

private theorem emissionBound_mono {n n' cost length : Nat} (hn : n ≤ n') :
    emissionBound n cost length ≤ emissionBound n' cost length := by
  have h₁ := Nat.mul_le_mul_right (cost+7) (Nat.mul_le_mul hn hn)
  unfold emissionBound
  omega

/-- A single counted continuation from the crossing seed to the physical
padded output tape, with a finite cell evaluator supplied by the caller. -/
theorem exec_crossingAndEmission (a d : Nat) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4)
    {m : Nat} (A : AdjacencyMatrix m) {L : Type} (cell : Program 14 L) (cost : Nat)
    (hcell : let q := paddingPrime d m
      let t := paddingIsolates a d m hd h₁ h₄
      let n := paddedOrder m q t
      let frame := emissionFrame a d m hd h₁ h₄ (List.ofFn A.bits)
      ∀ i f acc, i < n*n →
        ∃ u ≤ cost, Exec cell cell.start (cellState frame i f acc) u
          (paddedBitAt A q t i, cellState frame i f acc)) :
    ∃ time out, time ≤ crossingAndEmissionBound a d m cost ∧
      Exec (crossingAndEmission a d cell) (crossingAndEmission a d cell).start
        (crossingInput d m (List.ofFn A.bits)) time (true,out) ∧
      out 0 = (padMatrix a d hd h₁ h₄ A).encode := by
  let q := paddingPrime d m
  let t := paddingIsolates a d m hd h₁ h₄
  let n := paddedOrder m q t
  let data := List.ofFn A.bits
  let frame := paddingFrame m q data
  let r := emissionFrame a d m hd h₁ h₄ data
  have h₇ : r 7 = Unary n := rfl
  have h₀ : r 0 = [] := rfl
  obtain ⟨c,hc,he⟩ := exec_firstCrossing a d m hd h₁ h₄ frame
  have hprep := exec_prepareEmission frame n (sourceCutoffNat m+q+2+t) t (8*q-t) rfl
  change Exec prepareEmission prepareEmission.start r _ _ at hprep
  obtain ⟨u, out, hu, hem, hout⟩ := exec_emitGraph A q t cost cell r h₇ hcell
  have hj := exec_seq _ _ hprep hem
  have hk := StackControl.exec_widenRight (A := Unit) _ hj
  have h := StackControl.exec_choose _ (StackControl.widenLeft (stop 14 false))
    (StackControl.widenRight (A := Unit) (seq prepareEmission (emitGraph cell))) he hk
  refine ⟨_, out, ?_, h, hout⟩
  have ht := (paddingIsolates_spec a d m hd h₁ h₄).2.1
  have hn : n ≤ paddingOrderCoefficient d*(m+1) := paddedOrder_le_linear d m t ht
  have hr : 8*q-t ≤ crossingSize d m := by
    have hcap := (crossing_caps d m).1
    change paddedOrder m q 0 + (8*q+1) ≤ crossingSize d m at hcap
    omega
  have htime := prepareEmissionTime_mono hn hr
  have hu' := hu.trans (emissionBound_mono (cost := cost) (length := (r 0).length) hn)
  rw [h₀, List.length_nil] at hu'
  unfold crossingAndEmissionBound
  dsimp only
  omega

def inputRegister (j : Fin 9) : Fin 15 :=
  ⟨j.val, by have := j.isLt; omega⟩

theorem inputRegister_injective : Function.Injective inputRegister := by
  intro x y h
  exact Fin.ext (congrArg (fun j : Fin 15 => j.val) h)

def inputRegisters (r : Registers 8) : Registers 14 :=
  fun j => if h : j.val < 9 then r ⟨j.val,h⟩ else []

theorem exec_inputLift {L : Type} (p : Program 8 L) {q : L}
    {r out : Registers 8} {time : Nat} {b : Bool} (h : Exec p q r time (b,out)) :
    Exec (StackFrame.lift inputRegister p) q (inputRegisters r) time (b,inputRegisters out) := by
  have hp : StackFrame.pull inputRegister (inputRegisters r) = r := by
    funext j
    simp [StackFrame.pull, inputRegisters, inputRegister, j.isLt]
  obtain ⟨res, he, ho, hf⟩ := StackFrame.exec_lift inputRegister inputRegister_injective p h _ hp
  have hr : res = inputRegisters out := by
    funext j
    by_cases hj : j.val < 9
    · let k : Fin 9 := ⟨j.val,hj⟩
      have hk : inputRegister k = j := Fin.ext rfl
      have h := congrFun ho k
      simpa [StackFrame.pull, hk, inputRegisters, hj, k] using h
    · have hne (k : Fin 9) : j ≠ inputRegister k := by
        intro h
        exact hj (h ▸ k.isLt)
      simpa [inputRegisters,hj] using hf j hne
  rwa [hr] at he

theorem inputRegisters_initial (word : Word) :
    inputRegisters (fun j => if j = 0 then word else []) =
      (fun j : Fin 15 => if j = 0 then word else []) := by
  funext j
  fin_cases j <;> rfl

def parsedInput (m : Nat) (data : Word) : Registers 14 :=
  inputRegisters (MachineVerifier.symmetryBase m data [])

private def emptyBranch {L : Type} (_ : Program 14 L) :=
  StackControl.widenRight (A := L) (StackWords.clear (k := 14) 0)

def paddingProgram {Seed Cell : Type} (a d : Nat)
    (seed : Program 14 Seed) (cell : Program 14 Cell) :=
  StackControl.choose (StackFrame.lift inputRegister validatedInput)
    (StackControl.widenLeft (B := Bool) (seq seed (crossingAndEmission a d cell)))
    (emptyBranch (seq seed (crossingAndEmission a d cell)))

def paddingEncoding {Seed Cell : Type} (a d : Nat)
    (es : Encoding Seed) (ec : Encoding Cell) :=
  StackControl.chooseEncoding validatedInputEncoding
    ((es.sum (crossingAndEmissionEncoding a d ec)).sum Encoding.bool)

/-- The seed producer and individual cell evaluator are the two interfaces
needed to finish the exact single-tape padding transducer. -/
theorem padWord_polyTime_of_seed_and_cell (a d : Nat) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4)
    {Seed Cell : Type} (seed : Program 14 Seed) (cell : Program 14 Cell)
    (es : Encoding Seed) (ec : Encoding Cell)
    (seedCost cellCost : Nat → Nat)
    (hsPoly : PolynomialBound seedCost) (hcPoly : PolynomialBound cellCost)
    (hseed : ∀ m (A : AdjacencyMatrix m), ∃ u ≤ seedCost m,
      Exec seed seed.start (parsedInput m (List.ofFn A.bits)) u
        (true, crossingInput d m (List.ofFn A.bits)))
    (hcell : ∀ m (A : AdjacencyMatrix m),
      let q := paddingPrime d m
      let t := paddingIsolates a d m hd h₁ h₄
      let n := paddedOrder m q t
      let frame := emissionFrame a d m hd h₁ h₄ (List.ofFn A.bits)
      ∀ i f acc, i < n*n →
        ∃ u ≤ cellCost m, Exec cell cell.start (cellState frame i f acc) u
          (paddedBitAt A q t i, cellState frame i f acc)) :
    PolyTime (padWord a d hd h₁ h₄) := by
  obtain ⟨bound,hpoly,hex⟩ := exec_validatedInput
  obtain ⟨c,k,hck⟩ := hsPoly.add (crossingAndEmissionBound_polynomial a d hcPoly)
  let fullBound := fun m => 2*bound m + m + powerBound c k m + 2
  have hfull : PolynomialBound fullBound :=
    ((((PolynomialBound.constant 2).mul hpoly).add PolynomialBound.identity).add
      (PolynomialBound.power c k)).add (PolynomialBound.constant 2)
  let prog := paddingProgram a d seed cell
  let enc := paddingEncoding a d es ec
  apply StackCompile.polyTime_of_stack (compile prog enc) fullBound hfull
  intro word
  obtain ⟨t,regs,ht,he,ho⟩ := hex word
  have hv := exec_inputLift validatedInput he
  rw [inputRegisters_initial] at hv
  let valid := StackFrame.lift inputRegister validatedInput
  change Exec valid valid.start (fun j => if j = 0 then word else []) t
    ((AdjacencyMatrix.decode word).isSome,inputRegisters regs) at hv
  let combined := seq seed (crossingAndEmission a d cell)
  let yes := StackControl.widenLeft (B := Bool) combined
  let no := emptyBranch combined
  cases hp : AdjacencyMatrix.decode word with
  | none =>
    have hv' : Exec valid valid.start (fun j => if j = 0 then word else []) t
        (false,inputRegisters regs) := by simpa only [hp, Option.isSome_none] using hv
    let r := inputRegisters regs
    have hc := StackWords.exec_clear 0 r
    have hn : Exec no no.start r ((r 0).length+2) (true,set r 0 []) :=
      StackControl.exec_widenRight _ hc
    have h := StackControl.exec_choose valid yes no hv' hn
    have hs := StackMachine.runInput_length_le
      (compile valid validatedInputEncoding) t word (false,r) (compile_exec validatedInputEncoding hv') 0
    have hh := compile_exec enc h
    refine ⟨t+((r 0).length+2),set r 0 [], ?_, ?_, ?_⟩
    · dsimp [fullBound]
      change (r 0).length ≤ word.length+t at hs
      omega
    · exact hh
    · simp [padWord,hp]
  | some entry =>
    obtain ⟨m,A⟩ := entry
    rw [ho m A hp] at hv
    have hv' : Exec valid valid.start (fun j => if j = 0 then word else []) t
        (true,parsedInput m (List.ofFn A.bits)) := by simpa only [hp, Option.isSome_some, parsedInput] using hv
    obtain ⟨u,hu,hs⟩ := hseed m A
    obtain ⟨v,out,hv,hr,hout⟩ :=
      exec_crossingAndEmission a d hd h₁ h₄ A cell (cellCost m) (hcell m A)
    have hy := StackControl.exec_widenLeft (B := Bool) _ (exec_seq _ _ hs hr)
    have h := StackControl.exec_choose valid yes no hv' hy
    have hl := congrArg List.length (AdjacencyMatrix.encode_of_decode hp)
    simp only [AdjacencyMatrix.encode_length] at hl
    have hm : m ≤ word.length := by omega
    have htime := (Nat.add_le_add hu hv).trans ((hck m).trans (powerBound_mono c k hm))
    have hh := compile_exec enc h
    refine ⟨t+(u+v),out,?_,?_,?_⟩
    · dsimp [fullBound]
      omega
    · exact hh
    · simpa [padWord,hp] using hout

end GraphDomination45946.MachinePadding
