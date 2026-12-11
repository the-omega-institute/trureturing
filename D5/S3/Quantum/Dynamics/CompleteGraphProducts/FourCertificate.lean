/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificate
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificate
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Exact modular evidence for the bounded four-factor classifier. -/

import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Rows0
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Rows1
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Rows2
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Rows3

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificate

private def table (a b : ℕ) : List (Entry a b) :=
  match a, b with
  | 2, 2 => row_2_2
  | 2, 3 => row_2_3
  | 2, 4 => row_2_4
  | 2, 5 => row_2_5
  | 2, 6 => row_2_6
  | 2, 7 => row_2_7
  | 2, 8 => row_2_8
  | 2, 9 => row_2_9
  | 3, 3 => row_3_3
  | 3, 4 => row_3_4
  | 3, 5 => row_3_5
  | 3, 6 => row_3_6
  | 4, 4 => row_4_4
  | 4, 5 => row_4_5
  | 5, 5 => row_5_5
  | _, _ => []

private theorem tableCovered (a : Fin 6) (b : Fin 10) :
    rowCovered a.val b.val (table a.val b.val) = true := by
  fin_cases a
  · exact (show ∀ b : Fin 10, rowCovered 0 b.val (table 0 b.val) = true from by decide +kernel) b
  · exact (show ∀ b : Fin 10, rowCovered 1 b.val (table 1 b.val) = true from by decide +kernel) b
  · exact (show ∀ b : Fin 10, rowCovered 2 b.val (table 2 b.val) = true from by decide +kernel) b
  · exact (show ∀ b : Fin 10, rowCovered 3 b.val (table 3 b.val) = true from by decide +kernel) b
  · exact (show ∀ b : Fin 10, rowCovered 4 b.val (table 4 b.val) = true from by decide +kernel) b
  · exact (show ∀ b : Fin 10, rowCovered 5 b.val (table 5 b.val) = true from by decide +kernel) b

/-- Every admissible gcd-one quadruple has one of the exact modular
certificates used by the symbolic arity-four classifier. -/
theorem fourCertificateEvidence : FourCertificateEvidence :=
  evidenceOfTable table tableCovered


end D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificate
