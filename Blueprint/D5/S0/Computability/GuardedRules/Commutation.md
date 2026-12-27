# Commuting Guarded Counter Rules

## Abstract

Two guarded counter rules commute exactly when one is trivial, both make the same change under the same guard, or neither can touch the guard of the other.

A register is a counter that holds a natural number, and a state s assigns a number to every register, with finitely many nonzero entries. A guarded rule consists of two such vectors, a and d. It may fire when every register i holds at least d(i), and firing it removes d and adds a. This is one reaction of a chemical reaction network, one transition of a Petri net, or one fraction of a program in Conway's language FRACTRAN, where the entries are the exponents in a prime factorization.

Below, two rules are compared as maps on states: a rule that may not fire leaves the state unchanged. The question is when the order of two rules is irrelevant from every state.

**Definition 1.1 (Guarded rules).**

$$\begin{aligned}&\forall (I: \operatorname{Type}), \operatorname{Rule}\left(I\right)=\mathbb{N}^{(I)} \times \mathbb{N}^{(I)}\end{aligned}$$

*Formalization.* `D5/S0/Computability/GuardedRules/Commutation.Rule` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A rule r is a pair of finitely supported vectors, written (a_r, d_r). The first is added, and the second is the guard, which is required and then removed. The displacement of r is the integer change that one firing causes at each register, written with the letter delta.

$$
\begin{aligned}&\forall (I: \operatorname{Type})(r: \operatorname{Rule}\left(I\right)), \forall i \in I,\;\delta_{r}\left(i\right)=(a_{r}\left(i\right): \mathbb{Z})-(d_{r}\left(i\right): \mathbb{Z})\end{aligned}
$$

The rule acts on all states by a map T_r. The comparison of d_r with s is meant at every register, and a state in which the guard is missing is a fixed point.

$$
\begin{aligned}&\forall (I: \operatorname{Type})(r: \operatorname{Rule}\left(I\right))(s: \mathbb{N}^{(I)}),\\&\quad (d_{r}\leq s \Rightarrow T_{r}\left(s\right)=s-d_{r}+a_{r})\\&\quad \land (\neg (d_{r}\leq s) \Rightarrow T_{r}\left(s\right)=s)\end{aligned}
$$

A rule is reduced when no register is both required and refilled. For fractions this means lowest terms.

$$
\begin{aligned}&\forall (I: \operatorname{Type})(r: \operatorname{Rule}\left(I\right)), \operatorname{Reduced}\left(r\right) \Leftrightarrow \forall i \in I,\;a_{r}\left(i\right) \cdot d_{r}\left(i\right)=0\end{aligned}
$$

**Theorem 1.2 (Commuting maps of two guarded rules).**

$$\begin{aligned}&\forall (I: \operatorname{Type})(r, q: \operatorname{Rule}\left(I\right)),\\&T_{r} \circ T_{q}=T_{q} \circ T_{r} \Leftrightarrow\\&\quad (\delta_{r}=0 \lor \delta_{q}=0)\\&\quad \lor (\delta_{r}=\delta_{q} \land \forall i \in I,\;\delta_{r}\left(i\right)\neq 0 \Rightarrow d_{r}\left(i\right)=d_{q}\left(i\right))\\&\quad \lor ((\forall i \in I,\;\delta_{r}\left(i\right)\neq 0 \Rightarrow d_{q}\left(i\right)\leq \min\left(a_{r}\left(i\right), d_{r}\left(i\right)\right))\\&\quad \quad \land (\forall i \in I,\;\delta_{q}\left(i\right)\neq 0 \Rightarrow d_{r}\left(i\right)\leq \min\left(a_{q}\left(i\right), d_{q}\left(i\right)\right)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/GuardedRules/Commutation.commute_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The maps commute in exactly three situations. One rule never changes a state. Or both rules cause the same change and have the same guard wherever something changes. Or each rule keeps away from the guard of the other: at every register that r changes, the guard of q is at most the smaller of a_r and d_r, so firing r can neither enable nor disable q, and the same holds with the roles exchanged.

In the third situation neither rule influences whether the other may fire, and the two changes add up in either order. For the converse, suppose that firing r can enable or disable q. Choose a state that meets the guards with nothing to spare at the register responsible. There one order fires q and the other does not, and the two results agree only in the first two situations.

The set of registers may be infinite, and the rules need not be reduced.

**Definition 1.3 (Registers at which two rules interfere).**

$$\begin{aligned}&\forall (I: \operatorname{Type})(r, q: \operatorname{Rule}\left(I\right)), \operatorname{conflictSet}\left(r, q\right)=\\&\quad \{i \in I \mid (d_{r}\left(i\right)\neq 0 \land d_{q}\left(i\right)\neq 0) \lor (a_{r}\left(i\right)\neq 0 \land d_{q}\left(i\right)\neq 0) \lor (a_{q}\left(i\right)\neq 0 \land d_{r}\left(i\right)\neq 0)\}\end{aligned}$$

*Formalization.* `D5/S0/Computability/GuardedRules/Commutation.conflictSet` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A register belongs to the conflict set when both guards need it, or when one rule refills what the other needs. Two rules that merely add to the same register do not interfere.

**Theorem 1.4 (Reduced rules commute when they are equal or never interfere).**

$$\begin{aligned}&\forall (I: \operatorname{Type})(r, q: \operatorname{Rule}\left(I\right)),\;\operatorname{Reduced}\left(r\right) \Rightarrow \operatorname{Reduced}\left(q\right) \Rightarrow\\&\quad (T_{r} \circ T_{q}=T_{q} \circ T_{r} \Leftrightarrow r=q \lor \operatorname{conflictSet}\left(r, q\right)=\emptyset)\\&\quad \land (r\neq q \Rightarrow \forall i \in \operatorname{conflictSet}\left(r, q\right),\\&\quad \quad T_{r}\left(T_{q}\left(d_{r}+d_{q}-e_{i}\right)\right) \neq T_{q}\left(T_{r}\left(d_{r}+d_{q}-e_{i}\right)\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/GuardedRules/Commutation.commute_iff_of_reduced` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here e_i is the state with a single one, at the register i. For reduced rules the criterion becomes a disjointness condition: different rules commute exactly when no guard meets the other guard or the other numerator.

The second part names one state that decides. If i is a register of interference, take the sum of the two guards and lower it by one at i. If both guards need i, only the rule applied first can fire. If the numerator of one rule meets the guard of the other at i, the second rule can fire only after the first one.

Both rules must be reduced. The rule that requires one unit of C and returns it never changes a state, so it commutes with the rule that removes one unit of C, although the two rules are different and both guards need C. This example was checked by hand and is not compiled in Lean.

**Definition 1.5 (Separated families).**

$$\begin{aligned}&\forall (I, J: \operatorname{Type})(r: J \to \operatorname{Rule}\left(I\right)), \operatorname{Separated}\left(r\right) \Leftrightarrow\\&\quad (\forall j, t \in J,\;j\neq t \Rightarrow \forall i \in I,\;\neg (d_{r_{j}}\left(i\right)\neq 0 \land d_{r_{t}}\left(i\right)\neq 0))\\&\quad \land (\forall j, t \in J,\;\forall i \in I,\;\neg (d_{r_{j}}\left(i\right)\neq 0 \land a_{r_{t}}\left(i\right)\neq 0))\end{aligned}$$

*Formalization.* `D5/S0/Computability/GuardedRules/Commutation.Separated` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In a separated family every register is needed by at most one rule, and no rule refills a register that some rule needs. The second condition includes the case of one rule with itself.

**Theorem 1.6 (Separated families are the commuting families).**

$$\begin{aligned}&\forall (I, J: \operatorname{Type})(r: J \to \operatorname{Rule}\left(I\right)),\\&\quad \operatorname{Separated}\left(r\right) \Leftrightarrow (\forall j \in J,\;\operatorname{Reduced}\left(r_{j}\right)) \land (\forall j, t \in J,\;j\neq t \Rightarrow T_{r_{j}} \circ T_{r_{t}}=T_{r_{t}} \circ T_{r_{j}})\\&\quad \quad \land (\forall j, t \in J,\;j\neq t \Rightarrow r_{j}=r_{t} \Rightarrow d_{r_{j}}=0)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/GuardedRules/Commutation.separated_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a family of rules, finite or infinite, the supports alone decide: the family is separated exactly when all rules are reduced, any two of them commute, and only rules with zero guard are listed more than once. If all guards are nonzero, the last condition says that the rules are pairwise different.

From left to right, a rule listed twice needs each register of its guard twice, so its guard is zero. From right to left, apply the criterion for two reduced rules to each pair, and use reducedness for a rule with itself.

## References

- Truth anchor: `D5/S0/Computability/GuardedRules/Commutation.Rule`
- Truth anchor: `D5/S0/Computability/GuardedRules/Commutation.Separated`
- Truth anchor: `D5/S0/Computability/GuardedRules/Commutation.commute_iff`
- Truth anchor: `D5/S0/Computability/GuardedRules/Commutation.commute_iff_of_reduced`
- Truth anchor: `D5/S0/Computability/GuardedRules/Commutation.conflictSet`
- Truth anchor: `D5/S0/Computability/GuardedRules/Commutation.separated_iff`
