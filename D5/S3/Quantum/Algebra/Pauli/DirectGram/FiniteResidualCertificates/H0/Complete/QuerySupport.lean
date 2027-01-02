/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/QuerySupport
   generality: I
   mirror-B: none(waiver:Internal FiniteResidualCertificates/H0/Complete/QuerySupport definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Parameterized definitions and conditional proof composition; no fixed numerical certificate is asserted by this source role. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.ArraySizes

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_list_segment_join
    (xs left right : List Int) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c)
    (hl : (xs.drop a).take (b-a) = left)
    (hr : (xs.drop b).take (c-b) = right) :
    (xs.drop a).take (c-a) = left ++ right := by
  have hsplit : c-a = (b-a) + (c-b) := by omega
  have hstart : a + (b-a) = b := Nat.add_sub_of_le hab
  rw [hsplit, List.take_add, List.drop_drop, hstart, hl, hr]

theorem complete_list_segment_all (xs ys : List Int) (n : Nat)
    (hsize : xs.length = n) (h : (xs.drop 0).take (n-0) = ys) : xs = ys := by
  simp only [List.drop_zero, Nat.sub_zero] at h
  rw [← hsize, List.take_length] at h
  exact h

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
