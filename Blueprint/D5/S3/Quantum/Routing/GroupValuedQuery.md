# Reversible routing with group-valued registers

## Abstract

Reversible binary routing and clean-workspace memory queries with register values in an arbitrary group.

An address is a word of n bits. The workspace is a set of wires, one for every leaf of the binary tree of depth n, and the network route(a, w) acts on every state w of the workspace by controlled negations. The workspace clean(e) carries the enable bit e on its input wire and is clear elsewhere. The value of the wire at the leaf i is leaf(w, i).

A table D gives a register value D(a) to every address. Register values lie in a group, written additively, which need not be commutative. The amount read(w) is the sum of the entries D(i) over the leaves i that are set in w, in the order of the addresses.

A query acts on triples (a, w, r) of an address, a workspace and a register. It routes, adds the entries at the set leaves to the register one after the other, and routes back. The map unquery routes, subtracts the same entries in the opposite order, and routes back. The depth n, the group and the table are arbitrary.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs. The module on the reversible memory query states a related result over Mathlib for commutative groups, with a unitary matrix over the complex numbers for finite groups.

**Theorem 1.1 (Routing reaches the addressed leaf alone).**

$${(\forall a, e, \operatorname{leaf}\left(\operatorname{route}\left(a, \operatorname{clean}\left(e\right)\right), a\right) = e \land {(\forall i, \left(\neg {(i = a)}\right) \Rightarrow \operatorname{leaf}\left(\operatorname{route}\left(a, \operatorname{clean}\left(e\right)\right), i\right) = 0)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Routing/GroupValuedQuery.route_reaches_addressed_leaf` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is Omega.Computability.ReversibleRouting.route_clean_leaf.

**Theorem 1.2 (The effect of a query).**

$${(\forall a, r, \left({(\forall w, \operatorname{query}\left(a, w, r\right) = {(a, w, r + \operatorname{read}\left(\operatorname{route}\left(a, w\right)\right))})} \land \operatorname{query}\left(a, \operatorname{clean}\left(1\right), r\right) = {(a, \operatorname{clean}\left(1\right), r + \operatorname{D}\left(a\right))}\right) \land \operatorname{query}\left(a, \operatorname{clean}\left(0\right), r\right) = {(a, \operatorname{clean}\left(0\right), r)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Routing/GroupValuedQuery.query_effect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first part holds for every state of the workspace. The other two concern a clean workspace with and without the enable bit.

This combines query_apply, query_clean and query_idle of Omega.Computability.ReversibleRouting.

**Theorem 1.3 (A query is a bijection with an explicit inverse).**

$${(\forall s, \operatorname{unquery}\left(\operatorname{query}\left(s\right)\right) = s \land \operatorname{query}\left(\operatorname{unquery}\left(s\right)\right) = s)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Routing/GroupValuedQuery.query_reversible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The variable s runs over all triples of an address, a workspace and a register.

This combines Omega.Computability.ReversibleRouting.unquery_query and Omega.Computability.ReversibleRouting.query_unquery.

**Theorem 1.4 (The action on amplitudes).**

$${(\forall psi, \left(\left({(\forall s, \operatorname{unact}\left(\operatorname{act}\left(psi\right), s\right) = \operatorname{psi}\left(s\right))} \land {(\forall s, \operatorname{act}\left(\operatorname{unact}\left(psi\right), s\right) = \operatorname{psi}\left(s\right))}\right) \land {(\forall a, r, \operatorname{act}\left(psi, a, \operatorname{clean}\left(1\right), r\right) = \operatorname{psi}\left(a, \operatorname{clean}\left(1\right), r - \operatorname{D}\left(a\right)\right))}\right) \land {(\forall z, \operatorname{constantOff}\left(psi, z\right) \Rightarrow \operatorname{constantOff}\left(\operatorname{act}\left(psi\right), z\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Routing/GroupValuedQuery.amplitude_action` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An amplitude function psi assigns a value in an arbitrary type to every triple. The function act(psi) takes s to psi(unquery(s)), and unact(psi) takes s to psi(query(s)). The statement constantOff(psi, z) says that psi has the value z at every triple whose workspace differs from clean(1).

For complex amplitudes and z = 0, an amplitude function supported on the clean workspace is therefore sent to another one, with the register shifted by the entry at each address. For a finite group act is the pullback along a bijection of a finite set, so it preserves the sum of the squared absolute values. This last remark is not part of the theorem.

This combines unqueryAmplitude_queryAmplitude, queryAmplitude_unqueryAmplitude, queryAmplitude_clean and queryAmplitude_support of Omega.Computability.ReversibleRouting.

## References

- Truth anchor: `D5/S3/Quantum/Routing/GroupValuedQuery.amplitude_action`
- Truth anchor: `D5/S3/Quantum/Routing/GroupValuedQuery.query_effect`
- Truth anchor: `D5/S3/Quantum/Routing/GroupValuedQuery.query_reversible`
- Truth anchor: `D5/S3/Quantum/Routing/GroupValuedQuery.route_reaches_addressed_leaf`
