/- GID: D5/S3/Combinatorics/Graph/UniDomination/RX3C/RX3CEmission
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: RX3 C Emission for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.RX3C.RX3CCellMachine

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Foucaud45946.Machine
open Complexity StackProgram GraphDomination45946 GraphDomination45946.MachinePadding CellBlock
open Complexity.StackMachine (set)

def emitRX3C : CellBlock :=
  ⟨emitGraph cellEvaluator.program, emitGraphEncoding cellEvaluator.encoding⟩

def cellCost (n : Nat) : Nat := 175*(n*n+1)

theorem cellCost_polynomial : PolynomialBound cellCost :=
  (PolynomialBound.constant 175).mul
    ((PolynomialBound.identity.mul PolynomialBound.identity).add (PolynomialBound.constant 1))

theorem parameters_length_le (p : Nat) (hp : 8 ≤ p) :
    (parameters p).length ≤ (p*p)*(p*p) := by
  have hd := sourceOrder_arithmetic p hp
  have hb := gadgetBonusCount_le p
  have ha : gadgetBase p ≤ p := (Nat.sub_le ..).trans (Nat.div_le_self _ _)
  have h₀ : 5 ≤ p*p := by nlinarith
  have h₁ := Nat.mul_le_mul_right (p*p) h₀
  have h₂ : p ≤ p*p := by nlinarith
  change 5*(p*p) ≤ (p*p)*(p*p) at h₁
  unfold parameters
  simp only [List.length_append, List.length_cons, List.length_replicate]
  omega

def emissionCost (p l : Nat) : Nat := emissionBound (p*p) (cellCost (p*p)) l

theorem emissionCost_polynomial (p : Nat → Nat) (hp : PolynomialBound p) :
    PolynomialBound (fun l => emissionCost (p l) l) :=
  emissionBound_polynomial _ _ _ (hp.mul hp) (cellCost_polynomial.comp (hp.mul hp))
    PolynomialBound.identity

/-- The counted emitter writes the exact adjacency word once the incidence
matrix and the four arithmetic parameters are in the indicated registers. -/
theorem run_emitRX3C (p : Nat) (hp : 8 ≤ p) (data : Word) (frame : CellRegisters)
    (hwork : WorkEmpty frame) (h₇ : frame 7 = Unary (p*p))
    (h₁₁ : frame 11 = data) (h₁₃ : frame 13 = Unary (3*p))
    (h₁₄ : frame 14 = parameters p) (hlen : data.length = (3*p)*(3*p)) :
    ∃ out, Run emitRX3C (cellState frame 0 ((p*p)*(p*p)) []) true out
      (emissionCost p (frame 0).length) ∧
      out 0 = (sourceMatrix (payloadBits p data) hp).encode := by
  let n := p*p
  let bits := cellsFrom (rxFlatCell p data) 0 (n*n)
  have hn₂ : 9 ≤ n := by dsimp [n]; nlinarith
  have hm : (3*p)*(3*p) ≤ n*n := by
    have h := Nat.mul_le_mul_right n hn₂
    simpa [n, show 3*p*(3*p) = 9*(p*p) by ring] using h
  have hn : n ≤ n*n := by
    simpa using Nat.mul_le_mul_right n (show 1 ≤ n by omega)
  have hc : ∀ i f acc, 0 ≤ i → i < 0+n*n →
      ∃ u ≤ cellCost n, Exec cellEvaluator.program cellEvaluator.program.start
        (cellState frame i f acc) u (rxFlatCell p data i, cellState frame i f acc) := by
    intro i f acc _ hi
    let r := cellState frame i f acc
    have hw : WorkEmpty r := by
      intro j hj
      fin_cases j <;> simp_all [r,cellState,WorkEmpty,cellWork]
    have hdata : r 11 = data := h₁₁
    have h := run_cellEvaluator r p i (n*n) hp (by simpa [n] using hi) hw rfl h₇ h₁₃ h₁₄
      (by omega) hn (parameters_length_le p hp) hm (by rw [hdata,hlen]; exact hm)
    rw [hdata] at h
    exact h
  obtain ⟨u, hu, he⟩ := exec_emitCells cellEvaluator.program frame (rxFlatCell p data)
    0 (n*n) (cellCost n) [] hc
  simp only [Nat.zero_add, List.append_nil] at he
  let r := cellState frame (n*n) 0 bits.reverse
  obtain ⟨out,hf,hout⟩ := exec_finishEmission r n bits.reverse h₇ rfl
  have h := exec_seq _ _ he hf
  refine ⟨out, ⟨_, ?_, h⟩, ?_⟩
  · have hl : bits.length = n*n := by simp [bits,cellsFrom]
    have h₀ : r 0 = frame 0 := rfl
    simp only [List.length_reverse, hl, h₀, emissionCost, emissionBound]
    change u + ((frame 0).length+2*(n*n)+2*n+8) ≤
      n*n*(cellCost n+7)+2*n+(frame 0).length+10
    rw [Nat.mul_add] at hu ⊢
    omega
  · rw [hout, List.reverse_reverse]
    exact rxCells_encode hp data

theorem run_emitRX3C_fromDecoded (word : Word) (p : Nat) (I : Instance p) (hp : 8 ≤ p)
    (hd : Instance.decode word = some ⟨p,I⟩) (frame : CellRegisters)
    (hwork : WorkEmpty frame) (h₇ : frame 7 = Unary (p*p))
    (h₁₁ : readOrder word = some (p,frame 11)) (h₁₃ : frame 13 = Unary (3*p))
    (h₁₄ : frame 14 = parameters p) :
    ∃ out, Run emitRX3C (cellState frame 0 ((p*p)*(p*p)) []) true out
      (emissionCost p (frame 0).length) ∧ out 0 = rx3cToPacking word := by
  obtain ⟨data,hread,hlen,hbits⟩ := Instance.decode_payload hd
  rw [h₁₁] at hread
  have he : frame 11 = data := (Prod.mk.inj (Option.some.inj hread)).2
  obtain ⟨out, hrun, hout⟩ := run_emitRX3C p hp data frame hwork h₇ he h₁₃ h₁₄ hlen
  refine ⟨out,hrun,?_⟩
  rw [hout, rx3cToPacking, hd]
  simp only [hp,dite_true,hbits]

end Foucaud45946.Machine
