/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/VerifierConsumer
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Verifier Consumer for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.MatrixParser

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace GraphDomination45946.MachineVerifier

open Complexity StackProgram

/-- The decision required of the continuation on the parser's output. -/
def verifyParsed (a d n : Nat) (data cert : Word) : Bool :=
  verifyWord a d (List.replicate n true ++ false :: data) cert

theorem verifyWord_from_layout (a d : Nat) (word cert : Word) :
    verifyWord a d word cert =
      match layout word cert with
      | none => false
      | some (n, data) => verifyParsed a d n data cert := by
  cases hh : readOrder word with
  | none => simp [layout, hh, verifyWord, AdjacencyMatrix.decode]
  | some result =>
    obtain ⟨n, data⟩ := result
    by_cases hm : data.length = n * n
    · by_cases hc : cert.length = n
      · simp [layout, hh, hm, hc, verifyParsed, readOrder_spec hh]
      · by_cases hv : MatrixValid n (fun i => data[i.val]'(hm.symm ▸ i.isLt)) <;>
          simp [layout, hh, hm, hc, hv, verifyWord, AdjacencyMatrix.decode]
    · simp [layout, hh, hm, verifyWord, AdjacencyMatrix.decode]

theorem parseLayout_spec {input : Word} {n : Nat} {data cert : Word}
    (h : parseLayout input = some (n, data, cert)) :
    data.length = n * n ∧ cert.length = n ∧ n ≤ input.length := by
  unfold parseLayout at h
  cases hp : StackPair.decodePair input with
  | none => simp [hp] at h
  | some pair =>
    obtain ⟨word, ys⟩ := pair
    simp only [hp, Option.bind_some] at h
    unfold layout at h
    cases hr : readOrder word with
    | none => simp [hr] at h
    | some entry =>
      obtain ⟨m, bits⟩ := entry
      by_cases hs : bits.length = m * m ∧ ys.length = m
      · obtain ⟨rfl, rfl, rfl⟩ : m = n ∧ bits = data ∧ ys = cert := by simpa [hr, hs] using h
        have hw := (StackPair.decodePair_eq_some_iff input word ys).mp hp
        have hl := congrArg List.length (readOrder_spec hr)
        simp only [List.length_append, List.length_replicate, List.length_cons] at hl
        have hi := congrArg List.length hw
        simp only [pairWords, List.length_append, List.length_replicate, List.length_cons] at hi
        exact ⟨hs.1, hs.2, by omega⟩
      · simp [hr, hs] at h

def parsedDecision (a d : Nat) (input : Word) : Bool :=
  match parseLayout input with
  | none => false
  | some (n, data, cert) => verifyParsed a d n data cert

theorem parsedDecision_pair (a d : Nat) (word cert : Word) :
    parsedDecision a d (pairWords word cert) = verifyWord a d word cert := by
  rw [verifyWord_from_layout]
  cases hl : layout word cert <;> simp [parsedDecision, parseLayout, hl]

end GraphDomination45946.MachineVerifier
