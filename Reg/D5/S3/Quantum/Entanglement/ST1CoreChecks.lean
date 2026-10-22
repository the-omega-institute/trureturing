import D5.S3.Quantum.Entanglement.PrimeBipartiteReplicaContraction
import D5.S3.Quantum.Entanglement.PrimeBipartitePauli
import D5.S3.Quantum.Entanglement.PrimeReplicaCovariance

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open scoped BigOperators Classical
open D5.S3.Quantum.Entanglement.PrimeBipartiteReplica

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.phase
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.phase

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.amplitudeScale
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.amplitudeScale

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.graphState
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.graphState

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.Replica
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.Replica

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.delta
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.delta

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.sourceZ
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.sourceZ

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.nativeZ
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.nativeZ

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.SPrime
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.SPrime

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.replicaMatrix
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.replicaMatrix

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.native_eq_conj_source
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.native_eq_conj_source

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.scale_sq
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.scale_sq

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.graphState_normalized
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.graphState_normalized

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.nativeZ_one
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.nativeZ_one

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.splitReplicas
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.splitReplicas

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.phase_sum_eq_matrix
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.phase_sum_eq_matrix

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.sourceZ_rank
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.sourceZ_rank

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.nativeZ_rank
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.nativeZ_rank

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.nativeZ_positive
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.nativeZ_positive

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.graphState_entropy
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.graphState_entropy

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.pauliOp
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.pauliOp

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.IsPurePrimePauliStabilizer
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.IsPurePrimePauliStabilizer

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.pauliOp_action
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.pauliOp_action

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.phaseGradient
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.phaseGradient

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.graphState_pauli
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.graphState_pauli

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.pauliOp_reindex_action
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.pauliOp_reindex_action

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.pauli_reindex
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.pauli_reindex

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.reindexState
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.reindexState

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.nativeZ_reindex
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.nativeZ_reindex

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.sourceZ_reindex
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.sourceZ_reindex

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.SPrime_reindex
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.SPrime_reindex

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.norm_reindex
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.norm_reindex

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.partyReplicaEquiv
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.partyReplicaEquiv

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.nativeZ_party_permutation
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.nativeZ_party_permutation

#check @D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.SPrime_party_permutation
#print axioms D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.SPrime_party_permutation
