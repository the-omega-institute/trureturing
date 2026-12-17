/- GID: D5/S3/Quantum/Schatten/NikiforovS6/Refutation
   generality: I
   mirror-B: D5/B/S3/Quantum/Schatten/NikiforovS6/Refutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/Schatten/NikiforovS6/SpectralReduction.claim; result=D5/S3/Quantum/Schatten/NikiforovS6/Refutation.result; claim=D5/S3/Quantum/Schatten/NikiforovS6/SpectralReduction.claim
   digest: Nikiforov's class of symmetric sign matrices with six equal nonzero singular values is empty. -/

import D5.S3.Quantum.Schatten.NikiforovS6.AllWitnesses
import D5.S3.Quantum.Schatten.NikiforovS6.Assemble

/-!
Question 2.20 of Vladimir Nikiforov's *Extrema of graph eigenvalues*
(arXiv:1502.00359v1) and Question 3.12 of *Beyond graph energy*
(arXiv:1510.02850v2) ask whether the class (S_6) is empty.
-/

namespace D5.S3.Quantum.Schatten.NikiforovS6

/-- For every finite order, a real symmetric sign matrix cannot have exactly
six equal nonzero singular values. -/
theorem result : ¬ claim :=
  refute_from_evidence catalog catalog_evidence catalog_covers

end D5.S3.Quantum.Schatten.NikiforovS6
