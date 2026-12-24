# Step rules on a ring of positions

## Abstract

Two step rules on a ring of positions have, among nonempty sets, only the whole ring and the complements of residue classes modulo three as solutions, and each of three further rules singles out the whole ring.

**Theorem 1.1 (Rules that fill the ring).**

$$\forall n \in \mathbb{N},\; (1 \le n) \Rightarrow (\forall Y \in \operatorname{Set}\left(\operatorname{ZMod}\left(n\right)\right),\; (Y \ne \emptyset \land \left((\forall i \in \operatorname{ZMod}\left(n\right),\; (i \in Y) \Rightarrow (i+1 \in Y \lor i+2 \in Y)) \land (\forall i \in \operatorname{ZMod}\left(n\right),\; (i \in Y \land i+2 \in Y) \Rightarrow (i+1 \in Y \lor i+3 \in Y))\right)) \Rightarrow (\operatorname{TFAE}\left(Y = \operatorname{ZMod}\left(n\right), \forall i \in \operatorname{ZMod}\left(n\right),\; (i \in Y \land i+1 \in Y) \Rightarrow (i+2 \in Y), \forall i \in \operatorname{ZMod}\left(n\right),\; (i \in Y \land i+3 \in Y) \Rightarrow (i+1 \in Y), \forall i \in \operatorname{ZMod}\left(n\right),\; (i \in Y \land \left(i+1 \in Y \land \left(i+3 \in Y \land i+4 \in Y\right)\right)) \Rightarrow (i+2 \in Y)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CircularWords/RingClosureRules.ring_closure_tfae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ring has n positions, numbered modulo n, with n at least 1, and Y is a nonempty set of positions. The first hypothesis says that each member is followed by a member one or two places on. The second says that of two members i and i+2, the position i+1 or the position i+3 is a member. The operator TFAE says that the listed statements are pairwise equivalent. In particular, adding either the second or the third listed rule to the two hypotheses leaves the whole ring as the only nonempty solution. The fourth listed rule is implied by each of these two rules. It only excludes a hole that has two adjacent members on each side.

Two adjacent members exist. From a member i the first hypothesis gives i+1, or else i+2, and then the second gives i+1 or i+3. Suppose i and i+1 are members and i+2 is not. The first hypothesis at i+1 gives i+3, and the second at i+1 gives i+4, so the hole at i+2 has two adjacent members on each side. The fourth rule excludes this, so adjacent pairs move forward by one place, and by induction they reach every position. The second listed rule implies the fourth directly. The third implies it when applied at i+1, because i+1 and i+4 are members. The whole ring satisfies every rule.

The following examples are checked by hand and are not Lean declarations. On the integers the nonnegative numbers satisfy both hypotheses and the last three listed rules, so a finite ring is needed. The empty set satisfies them too. For n = 5 a single position violates only the first hypothesis. For n = 4 the two even positions violate only the second.

**Theorem 1.2 (The solutions of the two step rules).**

$$\forall n \in \mathbb{N},\; (1 \le n) \Rightarrow (\forall Y \in \operatorname{Set}\left(\operatorname{ZMod}\left(n\right)\right),\; (Y \ne \emptyset) \Rightarrow (((\forall i \in \operatorname{ZMod}\left(n\right),\; (i \in Y) \Rightarrow (i+1 \in Y \lor i+2 \in Y)) \land (\forall i \in \operatorname{ZMod}\left(n\right),\; (i \in Y \land i+2 \in Y) \Rightarrow (i+3 \in Y))) \Leftrightarrow (Y = \operatorname{ZMod}\left(n\right) \lor (3 \mid n \land \left(\exists c \in \operatorname{ZMod}\left(3\right),\; Y = \{i \in \operatorname{ZMod}\left(n\right) \mid \operatorname{residue}\left(i\right) \ne c\}\right)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CircularWords/RingClosureRules.ring_closure_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here the second rule is the stronger one: two members at distance two are followed directly by a third. The map residue takes a position modulo n to its class modulo 3, which is defined because 3 divides n. If 3 does not divide n, the two rules alone force the whole ring. If 3 divides n, there are exactly three other nonempty solutions, one for each residue class. Such a solution violates each of the last three rules listed in Theorem 1.1.

If Y contains three consecutive members i, i+1, i+2, the second rule at i gives i+3, so the triple moves forward and fills the ring. Otherwise start from two adjacent members a and a+1, which exist as in Theorem 1.1. The position a+2 is not a member, so the first rule at a+1 gives a+3 and the second gives a+4. Repeating this, the positions a+3k and a+3k+1 are members and a+3k+2 is not, for every natural k. If 3 did not divide n, then 3k = 2 modulo n for some k, and a+2 would be a member. So 3 divides n and Y is the complement of the class of a+2. Conversely, both rules hold for such a complement, by checking the three classes.

The weaker second hypothesis of Theorem 1.1 would not suffice here. For n = 4 the positions 0, 1 and 2 satisfy it together with the first rule. This example is checked by hand and is not a Lean declaration.

## References

- Truth anchor: `D5/S3/Combinatorics/CircularWords/RingClosureRules.ring_closure_classification`
- Truth anchor: `D5/S3/Combinatorics/CircularWords/RingClosureRules.ring_closure_tfae`
