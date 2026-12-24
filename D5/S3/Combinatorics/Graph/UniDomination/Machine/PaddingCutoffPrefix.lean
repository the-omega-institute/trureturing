/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/PaddingCutoffPrefix
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Padding Cutoff Prefix for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingPipeline

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

namespace GraphDomination45946.MachinePadding

open Complexity StackProgram
open Complexity.StackMachine (Registers set)

def cutoffFrame (m : Nat) (data : Word) : Registers 14 :=
  fun j => if j = 11 then data else if j = 13 then Unary m else []

def prepareCutoff :=
  seq (StackControl.moveWord (k := 14) 0 11 6) <|
  seq (StackWords.copy 2 13 6) <|
  seq (StackFrame.lift arithmeticRegister (StackPower.power 16 1)) <|
  seq (StackWords.transfer 3 10) <|
  seq (StackWords.increment 10) <|
  seq (StackWords.increment 10) (StackWords.transfer 2 7)

def prepareCutoffEncoding :=
  StackControl.moveEncoding.sum <|
  StackWords.copyMapEncoding.sum <|
  (StackPower.encoding 16 1).sum <|
  (Encoding.fin 3).sum <|
  Encoding.bool.sum <|
  Encoding.bool.sum (Encoding.fin 3)

def prepareCutoffTime (m length : Nat) :=
  StackPower.time 16 1 m + 39*m + 4*length + 20

theorem prepareCutoffTime_polynomial :
    PolynomialBound (fun m => prepareCutoffTime m (m*m)) :=
  ((((StackPower.polynomialBound_time 16 1).add
    ((PolynomialBound.constant 39).mul PolynomialBound.identity)).add
    ((PolynomialBound.constant 4).mul (PolynomialBound.identity.mul PolynomialBound.identity))).add
    (PolynomialBound.constant 20))

theorem exec_prepareCutoff (m : Nat) (data : Word) :
    Exec prepareCutoff prepareCutoff.start (parsedInput m data) (prepareCutoffTime m data.length)
      (true, scanRegisters (cutoffFrame m data) m 0 0 (cutoffFuel m)) := by
  let r := parsedInput m data
  let s := set (set r 0 []) 11 data
  let u := set s 13 (Unary m)
  let v := set u 3 (Unary (16*m))
  let w := set (set v 3 []) 10 (Unary (16*m))
  let x := set w 10 (Unary (16*m+1))
  let y := set x 10 (Unary (16*m+1+1))
  have hr₀ : r 0 = data := rfl
  have hr₁₁ : r 11 = [] := rfl
  have h₁ := StackControl.exec_moveWord (k := 14) 0 11 6 (by decide) (by decide) (by decide) r rfl
  rw [hr₀, hr₁₁] at h₁
  simp only [List.length_nil, Nat.zero_add] at h₁
  have h₂ := StackWords.exec_copy (k := 14) 2 13 6 (by decide) (by decide) (by decide) s rfl
  have hs₂ : s 2 = Unary m := rfl
  have hs₁₃ : s 13 = [] := rfl
  rw [hs₂, hs₁₃, List.length_replicate] at h₂
  simp only [List.length_nil, Nat.zero_add] at h₂
  have h₃ : Exec (StackFrame.lift arithmeticRegister (StackPower.power 16 1))
      (StackPower.power 16 1).start u (StackPower.time 16 1 m) (true,v) := by
    simpa only [pow_one] using exec_power_lift 16 1 m u rfl rfl rfl rfl rfl
  have h₄ := StackWords.exec_transfer (k := 14) 3 10 (by decide) v
  have hv : v 3 = Unary (16*m) := rfl
  have hv₁₀ : v 10 = [] := rfl
  rw [hv, hv₁₀, List.reverse_replicate, List.append_nil, List.length_replicate] at h₄
  have h₅ := StackWords.exec_increment (k := 14) 10 w (16*m) rfl
  have h₆ := StackWords.exec_increment (k := 14) 10 x (16*m+1) rfl
  have h₇ := StackWords.exec_transfer (k := 14) 2 7 (by decide) y
  have hy₂ : y 2 = Unary m := rfl
  have hy₇ : y 7 = [] := rfl
  rw [hy₂, hy₇, List.reverse_replicate, List.append_nil, List.length_replicate] at h₇
  have hout : set (set y 2 []) 7 (Unary m) =
      scanRegisters (cutoffFrame m data) m 0 0 (cutoffFuel m) := by
    funext j
    fin_cases j <;> simp [y,x,w,v,u,s,r,parsedInput,inputRegisters,
      MachineVerifier.symmetryBase,StackFrame.extend,MachineVerifier.parsed,
      StackPair.unpacked, StackPair.input, cutoffFrame, scanRegisters, cutoffFuel, Nat.add_assoc]
  rw [hout] at h₇
  have h := exec_seq _ _ h₁ (exec_seq _ _ h₂ (exec_seq _ _ h₃
    (exec_seq _ _ h₄ (exec_seq _ _ h₅ (exec_seq _ _ h₆ h₇)))))
  have ht : 4*data.length+6+(5*m+6+(StackPower.time 16 1 m+
      (2*(16*m)+2+(2+(2+(2*m+2)))))) = prepareCutoffTime m data.length := by
    unfold prepareCutoffTime
    omega
  rwa [ht] at h

def cutoffOutput (m : Nat) (data : Word) : Registers 14 :=
  scanRegisters (cutoffFrame m data) m (sourceCutoffNat m) (sourceCutoffNat m)
    (cutoffFuel m-(sourceCutoffNat m+1))

def computeCutoff := seq prepareCutoff cutoffProgram
def computeCutoffEncoding := prepareCutoffEncoding.sum (scanEncoding 16 1)

def computeCutoffBound (m : Nat) := prepareCutoffTime m (m*m) + cutoffBound m

theorem computeCutoffBound_polynomial : PolynomialBound computeCutoffBound :=
  prepareCutoffTime_polynomial.add cutoffBound_polynomial

theorem exec_computeCutoff (m : Nat) (data : Word) (hl : data.length = m*m) :
    ∃ time ≤ computeCutoffBound m,
      Exec computeCutoff computeCutoff.start (parsedInput m data) time (false, cutoffOutput m data) := by
  obtain ⟨time,ht,he⟩ := exec_cutoff m (cutoffFrame m data)
  have h := exec_seq _ _ (exec_prepareCutoff m data) he
  refine ⟨prepareCutoffTime m data.length+time, ?_, h⟩
  rw [hl]
  unfold computeCutoffBound
  omega

def exhaustionBranch {L : Type} (_ : Program 14 L) :=
  StackControl.widenLeft (B := L) (stop 14 false)

def fromCutoff {L : Type} (findPrimeAndSeed : Program 14 L) :=
  StackControl.choose computeCutoff
    (exhaustionBranch findPrimeAndSeed) (StackControl.widenRight (A := Unit) findPrimeAndSeed)

def fromCutoffEncoding {L : Type} (enc : Encoding L) :=
  StackControl.chooseEncoding computeCutoffEncoding (Encoding.unit.sum enc)

/-- Input validation, the cutoff scan, the first-crossing scan and complete
output emission are composed here. The remaining finite programs are the
prime-and-seed producer from the cutoff output and the single-cell evaluator. -/
theorem padWord_polyTime_of_primeSeed_and_cell (a d : Nat) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4)
    {Seed Cell : Type} (seed : Program 14 Seed) (cell : Program 14 Cell)
    (es : Encoding Seed) (ec : Encoding Cell)
    (seedCost cellCost : Nat → Nat)
    (hsPoly : PolynomialBound seedCost) (hcPoly : PolynomialBound cellCost)
    (hseed : ∀ m (A : AdjacencyMatrix m), ∃ u ≤ seedCost m,
      Exec seed seed.start (cutoffOutput m (List.ofFn A.bits)) u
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
  refine padWord_polyTime_of_seed_and_cell a d hd h₁ h₄ (fromCutoff seed) cell
    (fromCutoffEncoding es) ec (fun m => computeCutoffBound m + seedCost m) cellCost
    (computeCutoffBound_polynomial.add hsPoly) hcPoly ?_ hcell
  intro m A
  obtain ⟨t,ht,hc⟩ := exec_computeCutoff m (List.ofFn A.bits) (by simp)
  obtain ⟨u,hu,hs⟩ := hseed m A
  have hx := StackControl.exec_widenRight (A := Unit) _ hs
  have h := StackControl.exec_choose computeCutoff (exhaustionBranch seed)
    (StackControl.widenRight (A := Unit) seed) hc hx
  exact ⟨t+u, Nat.add_le_add ht hu, h⟩

end GraphDomination45946.MachinePadding
