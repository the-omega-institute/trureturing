---
slug: kubota-sekido-yata-yoshino-2026-grover-four-eigenvalue-transfer
bibkey: kubotasekidoyatayoshino2026grovertransfer
doi: 10.48550/arXiv.2506.02530
url: https://arxiv.org/abs/2506.02530v2
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Dynamics/GroverFourEigenvalueTransfer.result
---

# Perfect Grover state transfer with four distinct adjacency eigenvalues

## Problem

Sho Kubota, Hiroto Sekido, Harunobu Yata and Kiyoto Yoshino ask Question 6.4
in §6, p. 19 of *Strongly regular and strongly walk-regular graphs that
admit perfect state transfer*, arXiv:2506.02530v2.

> Does there exist a connected \(k\)-regular graph with eigenvalues
> \(\{k,\pm\frac{k}{2},0\}\) that admits perfect state transfer?
> If not, prove that no such graph exists.

Section 2.1 fixes finite simple graphs. In §2.2, Definition 2.3 concerns
states on the arc space. With \(a\) an arc, put
\(d_{x,a}=\mathbf 1_{x=t(a)}/\sqrt{\deg(t(a))}\). Arc reversal is \(R\)
and the Grover matrix is \(U=R(2d^*d-I)\). A vertex-type state is
\(d^*e_x\). The existence question asks for distinct vertices \(x,y\), a
positive integer \(t\), and \(\gamma\in\mathbb C\) with \(|\gamma|=1\)
and \(U^t d^*e_x=\gamma d^*e_y\). Proposition 6.3 specifies the exact
set of distinct adjacency eigenvalues. [Question 6.4](https://arxiv.org/html/2506.02530v2#S6.Thmthm4)

## Motivation

Theorem 1.2, proved as Corollary 4.13, places every genuine strongly
walk-regular graph admitting perfect transfer in this four-eigenvalue
class. For instance the complement of the three-dimensional cube has
distinct eigenvalues \(4,2,0,-2\). A negative answer rules out transfer
throughout this class. The strongly regular cases
\(K_{2,2}\) and \(K_{2,2,2}\) are the positive cases of Theorem 1.1.

## Gap

Proposition 6.3 supplies the Chebyshev phase pattern and Theorem 5.1
supplies the multiplicity and triangle identities. Section 6 excludes
the listed realizations and leaves the general existence question open.
The diagonal condition at a transfer vertex relates the order and degree.

The current v2 text and the checked citing papers and adjacent Grover
classifications yielded no competing full answer. A separate journal
version and worldwide priority remain unverified.
[Preregistration #38086](https://github.com/the-omega-institute/trureturing/issues/38086)

## Route

For a connected \(k\)-regular graph with distinct vertices, \(k>0\).
Directly from the arcs, \(dd^*=I\), \(R^2=I\), and \(dRd^*=P=A/k\).
The entry formula for \(U\) gives \(Ud^*=Rd^*\) and
\(U^2d^*=2Ud^*P-d^*\). Thus \(dU^td^*=T_t(P)\) by the first-kind
Chebyshev recurrence.

Connectedness and the Laplacian kernel give \(E_1=J/n\). The other
projectors for \(P\) are \(E_0=I-4P^2+3J/n\),
\(E_+=2P^2+P-3J/n\) and \(E_-=2P^2-P-J/n\).
They have constant diagonal because \(P_{xx}=0\) and
\((P^2)_{xx}=1/k\). Orthogonality and exact spectral occurrence give
positive column mass at each vertex. The principal projector forces
the transfer phase to be one. The other projectors force unit
Chebyshev values. Their scalar recurrences have periods \(6,4,3\) at
\(1/2,0,-1/2\), while \(T_t(1)=1\). The residues with all magnitudes
one are \(0,6\bmod 12\). Residue zero gives the identity. At residue
six the compressed matrix is \(I-2E_0\). Transfer to a distinct
vertex forces \(E_0[x,x]=1/2\), hence \(n(8-k)=6k\).

The cubic identity \(A^3-(k^2/4)A=(3k^3/4)J/n\) gives
\(8nq=3k^3\), with \(q\) the number of edges induced by the
neighbors of \(x\). Each such edge corresponds to two closed
three-step walks based at \(x\). Combining the equations yields
\(16q=k^2(8-k)\). Among the positive integers below eight only
four satisfies divisibility by \(16\). Then \(k=4\) and \(n=6\).
The projector \(E_+\) has zero diagonal, hence zero column mass
everywhere, contradicting the presence of \(k/2\) in the spectrum.

## Falsifier

A finite simple connected regular graph with the exact specified
adjacency spectrum and transfer of the indicated arc states would
witness the existence assertion. The proof excludes such a witness
for every positive integer time.

## Evidence

The Lean module states claim as the existence assertion and result as its
literal negation. The spectrum is the real spectrum of the complex
adjacency matrix, expressed as exact set equality. Mathlib's Hermitian
spectrum theorem identifies this set with the range of its real
diagonal eigenvalues. The transfer equation uses the existing
CubicGroverTwiceOddPeriod.grover. The compressed walk is derived
inside the proof. The integer triangle count follows from Mathlib's
degree-sum formula applied to the induced neighbor graph.

The scoped Lean report records the literal negation and the axiom closure
of Classical.choice, Quot.sound, and propext. The Scribe source projects
the result with its versioned citation and full statement.

## Triage

- **Ordinary proof complete.** The question has a negative answer for the full source scope.
- **Known background.** The Chebyshev criterion, phase pattern and triangle formula have the source attributions above.
- **Literature consequence.** Theorem 1.2 extends the obstruction to genuine strongly walk-regular graphs.
- **Lean proof checked.** Independent review of the compiled source and repository acceptance remain pending.

## ASSUMED-UNVERIFIED

A separate journal version, the underlying thesis, and worldwide priority
remain unverified. The public result's typed four-slot Reg binding,
Scribe's frozen-source validation, and official acceptance remain pending. [Issue #38086](https://github.com/the-omega-institute/trureturing/issues/38086)
