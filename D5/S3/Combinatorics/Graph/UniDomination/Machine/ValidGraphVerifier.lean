/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/ValidGraphVerifier
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Valid Graph Verifier for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.VerifierConsumer
import D5.S3.Combinatorics.Graph.UniDomination.Machine.PackingCorrect
import D5.S3.Combinatorics.Graph.UniDomination.Machine.PackingThreshold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace GraphDomination45946.MachineVerifier

open Complexity StackProgram

def checkValidGraph (a d : Nat) := seq packingProgram (thresholdProgram a d)
def checkValidGraphEncoding (a d : Nat) := packingEncoding.sum (thresholdEncoding a d)

def validGraphBound (a d n : Nat) : Nat :=
  n * (5 * n + 8) + 10 * n + 14 + thresholdBound a d n

theorem validGraphBound_polynomial (a d : Nat) : PolynomialBound (validGraphBound a d) :=
  (((PolynomialBound.identity.mul
    (((PolynomialBound.constant 5).mul PolynomialBound.identity).add
      (PolynomialBound.constant 8))).add
    ((PolynomialBound.constant 10).mul PolynomialBound.identity)).add
    (PolynomialBound.constant 14)).add (thresholdBound_polynomial a d)

theorem exec_checkValidGraph (a d : Nat) {n : Nat} (A : AdjacencyMatrix n) (cert : Fin n → Bool) :
    ∃ t out, t ≤ validGraphBound a d n ∧
      Exec (checkValidGraph a d) (checkValidGraph a d).start
        (parsed n (List.ofFn A.bits) (List.ofFn cert)) t (verify a d A cert, out) := by
  obtain ⟨t, out, ht, hp, ho⟩ := exec_packing A cert
  cases hpack : packingCheck A cert with
  | false =>
    rw [hpack] at hp
    have h := exec_seq_failure packingProgram (thresholdProgram a d) hp
    exact ⟨t, out, by unfold validGraphBound; omega,
      by simpa [checkValidGraph, seq, verify, hpack] using h⟩
  | true =>
    let bits := List.ofFn fun j => decide (0 < (selectedNeighbors A cert j).card)
    rw [hpack, ho hpack] at hp
    obtain ⟨u, result, hu, he⟩ := exec_threshold a d n bits (by simp [bits])
    have hw : bits.count true = certificateWeight A cert := count_coverage A cert hpack
    rw [hw] at he
    have h := exec_seq packingProgram (thresholdProgram a d) hp he
    exact ⟨t + u, result, by unfold validGraphBound; omega,
      by simpa [checkValidGraph, seq, verify, hpack] using h⟩

def matrixBits (n : Nat) (data : Word) (h : data.length = n*n) : Fin (n*n) → Bool :=
  fun i => data[i.val]'(h.symm ▸ i.isLt)

def selectionBits (n : Nat) (cert : Word) (h : cert.length = n) : Fin n → Bool :=
  fun i => cert[i.val]'(h.symm ▸ i.isLt)

@[simp] theorem ofFn_matrixBits (n : Nat) (data : Word) (h : data.length = n*n) :
    List.ofFn (matrixBits n data h) = data := by
  apply List.ext_getElem
  · simp [h]
  · intros; simp [matrixBits]

@[simp] theorem ofFn_selectionBits (n : Nat) (cert : Word) (h : cert.length = n) :
    List.ofFn (selectionBits n cert h) = cert := by
  apply List.ext_getElem
  · simp [h]
  · intros; simp [selectionBits]

theorem verifyParsed_invalid (a d n : Nat) (data cert : Word) (hm : data.length = n*n)
    (hv : ¬MatrixValid n (matrixBits n data hm)) :
    verifyParsed a d n data cert = false := by
  have hv' := hv
  unfold matrixBits at hv'
  simp [verifyParsed, verifyWord, AdjacencyMatrix.decode, hm, hv']

theorem verifyParsed_valid (a d n : Nat) (data cert : Word) (hm : data.length = n*n)
    (hc : cert.length = n) (hv : MatrixValid n (matrixBits n data hm)) :
    verifyParsed a d n data cert = verify a d ⟨matrixBits n data hm, hv⟩ (selectionBits n cert hc) := by
  have hv' := hv
  unfold matrixBits at hv'
  simp [verifyParsed, verifyWord, AdjacencyMatrix.decode, hm, hc, hv', matrixBits, selectionBits]
  rfl

end GraphDomination45946.MachineVerifier
