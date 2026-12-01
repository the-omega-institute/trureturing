---
bibkey: wang2026quantumtimeseries
authors: Hai Wang
year: 2026
title: "Quantum Time Series Theory: Stationary Processes, Memory Spectra, and Measurement Records"
doi: 10.48550/arXiv.2611.23809
url: https://arxiv.org/abs/2611.23809v3
claim: "Conjecture IX.1 asks whether the order of a finite-Markov-order process extends to coherent interventions, and conjectures a nonempty failure class."
strata_touched:
  - D5/S3/Quantum/ProcessReconstruction/CoherentDelayOrderObstruction
  - D5/S3/Quantum/QuantumChannels/FiniteRecordVisibility
license: citation-only
triage: anchor
---

# Coherent tests of a stationary quantum process


## Verified locator

The pinned third revision records the operational order in Lemma V.5 and Appendix B.4. Section IX formulates the coherent order problem as Conjecture IX.1. [arXiv v3](https://arxiv.org/abs/2611.23809v3) · [DOI](https://doi.org/10.48550/arXiv.2611.23809) · [Conjecture IX.1](https://arxiv.org/html/2611.23809v3#S9.Thmtheorem1)

## Stationary delay and coherent readout

Section IX asks whether the operational order and domination by the stationary future extend to coherent interventions. The operational tests in Appendix B.4 use a fixed full-rank informationally complete measure-and-prepare menu. Coherent tests may retain a quantum register across slots. [Wang, Conjecture IX.1](https://arxiv.org/html/2611.23809v3#S9.Thmtheorem1)

Consider a two-qubit memory. Each slot exposes the first qubit, then exchanges the two memory qubits. The stationary memory is the normalized projection onto the symmetric subspace. Applying Pauli Z in one slot prepares the normalized complement of the symmetric Bell line spanned by |01⟩+|10⟩. Identity insertion preserves the stationary initial state and defines the consistency maps for finite windows. Two fixed measure-and-prepare outcomes replace both memory factors, including when the input is correlated with an earlier reference. One such outcome leaves the other qubit available to the future. With a full-rank informationally complete break, the example has Markov order two. [Taranto et al.](https://arxiv.org/abs/1810.10809)

A selected word of separate CP interventions pulls back to a positive product effect on the two original qubits. Its reachable probability is at most twice its stationary probability, with equality for the two opposite X-basis outcomes. A coherent tester stores the first input until the second input arrives and measures their singlet projector. That outcome has stationary probability zero and reachable probability 1/3. The coherent order therefore has no finite domination constant for this reachable future functional. Quantum combs provide the causal tester interpretation. [Chiribella, D’Ariano and Perinotti](https://doi.org/10.1103/PhysRevA.80.022339)

Mixing each seam state with the same weight e of maximally mixed noise gives an analytic full-rank family. Its exact largest likelihood ratio is (4−e)/(2+e) for product readouts and (4−e)/(3e) for coherent readouts. The optimal relative entropy over separable POVMs is (1−e)/3 times log((4−e)/(2+e)), attained by local X measurements. A coherent Bell measurement gives (1−e)/3 times log((4−e)/(3e)). The static ingredients are standard Bell-state and data-hiding geometry. The temporal assertion uses the specified delay dynamics and the causal access to both inputs. [Terhal, DiVincenzo and Leung](https://doi.org/10.1103/PhysRevLett.86.5807) · [Chefles](https://doi.org/10.1103/PhysRevA.69.050307) · [Ha and Kim](https://doi.org/10.1038/s41598-024-75149-y)


## Finite-record visibility

Theorem VI.9 establishes exact record invisibility for a unitarily preserved noncommutative block. The finite-instrument estimate applies when the same normalized Kraus instrument is repeated and its driven Heisenberg action on a unitary has operator-norm residual at most ε from multiplication by λ. For a record of length n, the trace distance between the original record and the record of the conjugated input is at most the square root of one minus the square of max(0, |λ|ⁿ − ε times the sum of the first n powers of |λ|). The estimate includes arbitrary finite untouched references and any grouping of observed outcomes. At zero residual the bound becomes the square root of one minus |λ|²ⁿ. The classification of partially preserved blocks in Section IX(ii) remains open. [Theorem VI.9](https://arxiv.org/html/2611.23809v3#S6.Thmtheorem9) · [Section IX(ii)](https://arxiv.org/html/2611.23809v3#S9.I1.ix2.p1.1)
