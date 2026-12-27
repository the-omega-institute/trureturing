# Functions Computed by Commuting Rules

## Abstract

Programs of commuting reduced rules compute exactly the sums of capped minima of quotients over disjoint inputs, plus at most one further input, and two kinds of remainder.

A finite list of guarded rules can compute a function. Put the arguments x_1, ..., x_p into p input registers and fixed constants into all others, let the rules fire until nothing is enabled, and read the output register. The program computes f when every schedule halts and leaves f(x) there, whatever order the schedule chooses. Reaction networks whose output settles at f(x) for every order of the reactions compute exactly the functions with a semilinear graph, by a theorem of Chen, Doty and Soloveichik. If the rules are reduced and commute pairwise, much less remains, and all of it can be written down.

A state is a vector of natural numbers with one entry for each register in I and finitely many nonzero entries; N^(I) is the set of all states. For a rule r, the vectors d_r and a_r are what a firing removes and adds, the displacement delta_r = a_r - d_r is an integer vector, and T_r is the map on states that fires r when it may fire and changes nothing otherwise. The rule is reduced when no register occurs in both a_r and d_r.

A word is a finite list of rule names, |w|_j counts the letter j in the word w, and run(r, w, s) is the state after applying the maps of its letters to s in order. The word is a maximal firing sequence from s when each letter is enabled at its turn and no rule is enabled at the end, and an infinite sequence of names is an infinite firing when all its finite beginnings can be fired.

**Definition 1.1 (Programs).**

$$\begin{aligned}&\forall (p: \mathbb{N}),\;\operatorname{Program}\left(p\right)=\\&\quad \{(I, J, r, \operatorname{in}, e, \operatorname{out}) \mid I,J\text{ are finite},\\&\quad \quad r: J \to \operatorname{Rule}\left(I\right),\;\operatorname{in}: \operatorname{Fin}\left(p\right) \to I\text{ is injective},\;e: I \to \mathbb{N},\;\operatorname{out} \in I\}\end{aligned}$$

*Formalization.* `D5/S0/Computability/GuardedRules/ComputedFunctions.Program` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

I is the set of registers, J names the rules r_j, the map in lists the input registers, e holds the constants, and out is the output register, which may be one of the inputs. The constants of input registers are not used.

In the initial state the input registers hold the arguments, and all others hold their constants.

$$
\begin{aligned}&\forall (p: \mathbb{N})(P=(I, J, r, \operatorname{in}, e, \operatorname{out}): \operatorname{Program}\left(p\right))(x: \mathbb{N}^{p}),\\&\quad (\forall k \in \operatorname{Fin}\left(p\right),\;\operatorname{start}\left(P, x\right)\left(\operatorname{in}\left(k\right)\right)=x\left(k\right)) \land (\forall i \in I \setminus \operatorname{range}\left(\operatorname{in}\right),\;\operatorname{start}\left(P, x\right)\left(i\right)=e\left(i\right))\end{aligned}
$$

The program computes f when no schedule runs for ever and every maximal firing sequence leaves f(x) in the output register.

$$
\begin{aligned}&\forall (p: \mathbb{N})(P=(I, J, r, \operatorname{in}, e, \operatorname{out}): \operatorname{Program}\left(p\right))(f: (\mathbb{N}^{p} \to \mathbb{N})),\;\operatorname{Computes}\left(P, f\right) \Leftrightarrow \forall x \in \mathbb{N}^{p},\\&\quad \neg (\exists \sigma \in (\mathbb{N} \to J),\;\operatorname{IsInfiniteFiring}\left(r, \operatorname{start}\left(P, x\right), \sigma\right)) \land\\&\quad (\forall w \in \operatorname{List}\left(J\right),\;\operatorname{IsMaximalWord}\left(r, \operatorname{start}\left(P, x\right), w\right) \Rightarrow \operatorname{run}\left(r, w, \operatorname{start}\left(P, x\right)\right)\left(\operatorname{out}\right)=f\left(x\right))\end{aligned}
$$

The program is commuting when its rules are reduced, have nonzero guards, are pairwise different and commute pairwise.

$$
\begin{aligned}&\forall (p: \mathbb{N})(P=(I, J, r, \operatorname{in}, e, \operatorname{out}): \operatorname{Program}\left(p\right)),\;\operatorname{Commuting}\left(P\right) \Leftrightarrow\\&\quad (\forall j \in J,\;\operatorname{Reduced}\left(r_{j}\right)) \land (\forall j \in J,\;d_{r_{j}}\neq 0) \land \operatorname{Injective}\left(r\right)\\&\quad \land (\forall j, t \in J,\;j\neq t \Rightarrow T_{r_{j}} \circ T_{r_{t}}=T_{r_{t}} \circ T_{r_{j}})\end{aligned}
$$

**Definition 1.2 (A capped minimum of quotients).**

$$\begin{aligned}&\forall (p: \mathbb{N})(C: \mathbb{N} \cup \{\infty\})(S: \operatorname{Finset}\left(\operatorname{Fin}\left(p\right)\right))(m, x: \mathbb{N}^{p}),\\&\quad ((C<\infty \lor S\neq \emptyset) \Rightarrow\\&\quad \quad \operatorname{floorMin}\left(C, S, m, x\right)=\min\left(C, \min_{i \in S} \lfloor \frac{x\left(i\right)}{m\left(i\right)} \rfloor\right))\\&\quad \land (C=\infty \land S=\emptyset \Rightarrow \operatorname{floorMin}\left(C, S, m, x\right)=0)\end{aligned}$$

*Formalization.* `D5/S0/Computability/GuardedRules/ComputedFunctions.floorMin` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The minimum over an empty set is infinite, so with S empty the value is C. If C is infinite as well, the value is set to zero. Quotients are rounded down, and a quotient by zero reads as zero.

**Definition 1.3 (Sums of capped minima).**

$$\begin{aligned}&\forall (p: \mathbb{N})(f: (\mathbb{N}^{p} \to \mathbb{N})),\;\operatorname{IsFloorSum}\left(f\right) \Leftrightarrow\\&\quad \exists (n: \mathbb{N})\;(S: \operatorname{Fin}\left(n\right) \to \operatorname{Finset}\left(\operatorname{Fin}\left(p\right)\right))\;(b: \operatorname{Fin}\left(n\right) \to \mathbb{N})\;(m: \mathbb{N}^{p})\;(C: \operatorname{Fin}\left(n\right) \to \mathbb{N} \cup \{\infty\})\;(g: \mathbb{N}^{p} \to \mathbb{N}),\\&\quad (\forall j \in \operatorname{Fin}\left(n\right),\;S_{j}\neq \emptyset) \land (\forall j, t \in \operatorname{Fin}\left(n\right),\;j\neq t \Rightarrow \operatorname{Disjoint}\left(S_{j}, S_{t}\right))\\&\quad \land (\forall j \in \operatorname{Fin}\left(n\right),\;1\leq b\left(j\right)) \land (\forall i \in \operatorname{Fin}\left(p\right),\;1\leq m\left(i\right))\\&\quad \land ((\exists c \in \mathbb{N},\;\forall x \in \mathbb{N}^{p},\;g\left(x\right)=c) \lor\\&\quad \quad (\exists o \in \operatorname{Fin}\left(p\right),\;\exists c \in \mathbb{N},\;(\forall j \in \operatorname{Fin}\left(n\right),\;\neg (o \in S_{j})) \land \forall x \in \mathbb{N}^{p},\;g\left(x\right)=x\left(o\right)+c))\\&\quad \land \forall x \in \mathbb{N}^{p},\;f\left(x\right)=g\left(x\right)+\sum_{j \in \operatorname{Fin}\left(n\right)} b\left(j\right) \cdot \operatorname{floorMin}\left(C_{j}, S_{j}, m, x\right)\end{aligned}$$

*Formalization.* `D5/S0/Computability/GuardedRules/ComputedFunctions.IsFloorSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An example is min(x_1, x_2) + 3 min(5, x_3 / 2) + x_4 + 7 with the quotient rounded down. No input may occur twice.

**Definition 1.4 (An input minus a multiple of a capped minimum).**

$$\begin{aligned}&\forall (p: \mathbb{N})(f: (\mathbb{N}^{p} \to \mathbb{N})),\;\operatorname{IsInputRemainder}\left(f\right) \Leftrightarrow\\&\quad \exists (o: \operatorname{Fin}\left(p\right))\;(M: \mathbb{N})\;(C: \mathbb{N} \cup \{\infty\})\;(S: \operatorname{Finset}\left(\operatorname{Fin}\left(p\right)\right))\;(m: \mathbb{N}^{p}),\\&\quad 1\leq M \land (\forall i \in \operatorname{Fin}\left(p\right),\;1\leq m\left(i\right)) \land \neg (o \in S)\\&\quad \land \forall x \in \mathbb{N}^{p},\;(f\left(x\right): \mathbb{Z})=x\left(o\right)-M \cdot \operatorname{floorMin}\left(\min\left(\lfloor \frac{x\left(o\right)}{M} \rfloor, C\right), S, m, x\right)\end{aligned}$$

*Formalization.* `D5/S0/Computability/GuardedRules/ComputedFunctions.IsInputRemainder` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

With S empty and C infinite this is the remainder of x_o on division by M. The set S may be empty.

**Definition 1.5 (A constant minus a multiple of a capped minimum).**

$$\begin{aligned}&\forall (p: \mathbb{N})(f: (\mathbb{N}^{p} \to \mathbb{N})),\;\operatorname{IsConstantRemainder}\left(f\right) \Leftrightarrow\\&\quad \exists (c, M, C: \mathbb{N})\;(S: \operatorname{Finset}\left(\operatorname{Fin}\left(p\right)\right))\;(m: \mathbb{N}^{p}),\\&\quad 1\leq M \land (\forall i \in \operatorname{Fin}\left(p\right),\;1\leq m\left(i\right)) \land M \cdot C\leq c\\&\quad \land \forall x \in \mathbb{N}^{p},\;(f\left(x\right): \mathbb{Z})=c-M \cdot \operatorname{floorMin}\left(C, S, m, x\right)\end{aligned}$$

*Formalization.* `D5/S0/Computability/GuardedRules/ComputedFunctions.IsConstantRemainder` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An example is 10 - 3 min(3, x_1), a function that decreases to a positive value.

**Theorem 1.6 (The functions computed by commuting programs).**

$$\begin{aligned}&\forall (p: \mathbb{N})(f: (\mathbb{N}^{p} \to \mathbb{N})),\\&\quad ((\exists P \in \operatorname{Program}\left(p\right),\;\operatorname{Commuting}\left(P\right) \land \operatorname{Computes}\left(P, f\right)) \Leftrightarrow \operatorname{IsFloorSum}\left(f\right) \lor \operatorname{IsInputRemainder}\left(f\right) \lor \operatorname{IsConstantRemainder}\left(f\right))\\&\quad \land ((\exists P \in \operatorname{Program}\left(p\right),\;\operatorname{Commuting}\left(P\right) \land \operatorname{Computes}\left(P, f\right)) \Rightarrow \exists c, b \in \mathbb{N},\;\forall x \in \mathbb{N}^{p},\\&\quad \quad f\left(x\right)\leq c+b \cdot \sum_{i \in \operatorname{Fin}\left(p\right)} x\left(i\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/GuardedRules/ComputedFunctions.computed_by_commuting_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ho-Lin Chen; David Doty; David Soloveichik (2014). *Deterministic function computation with chemical reaction networks*. DOI: [10.1007/s11047-013-9393-6](https://doi.org/10.1007/s11047-013-9393-6). URL: <https://arxiv.org/abs/1204.4176>.

*Commentary.*

A function is computed by a commuting program exactly when it has one of the three forms. In particular it grows at most linearly. The function min(1, x_1) + min(2, x_1), in which one input feeds two minima, is not among them. Its values at 0, 1, 2 and 3 are 0, 2, 3 and 3. A sum of the first form that is bounded and vanishes at zero is a multiple of min(C, x_1 / m) with the quotient rounded down, which cannot rise by two and then by one, and the two kinds of remainder are at most x_1 or never above their value at zero.

In a commuting family each register belongs to the guard of at most one rule, and no rule refills a guard. If the output register is in no guard, it only receives: each rule adds a multiple of its firing count, which is a minimum of quotients of inputs with a cap coming from the constant registers. This is the first form. If the output register is in the guard of some rule, no rule adds to it and only that rule takes from it. The other two forms describe the remainder, according to whether the output is an input register or a constant one.

Conversely, a sum is computed by one rule for each minimum and one more rule for the added constant, with extra registers that hold the caps, and each remainder is computed by a single rule.

Commuting programs have reduced rules by definition, and this matters. The single rule that requires one unit of X and one of C and returns C and a unit of the output is not reduced. With inputs x_1 in X and x_2 in C it computes x_1 when x_2 is positive and 0 otherwise, which has none of the three forms. The conditions on zero guards and on repeated rules cost nothing: a program with a zero guard never halts, and a repeated rule can be removed without changing the computed function. These examples and remarks were checked by hand and are not compiled in Lean.

## References

- Truth anchor: `D5/S0/Computability/GuardedRules/ComputedFunctions.IsConstantRemainder`
- Truth anchor: `D5/S0/Computability/GuardedRules/ComputedFunctions.IsFloorSum`
- Truth anchor: `D5/S0/Computability/GuardedRules/ComputedFunctions.IsInputRemainder`
- Truth anchor: `D5/S0/Computability/GuardedRules/ComputedFunctions.Program`
- Truth anchor: `D5/S0/Computability/GuardedRules/ComputedFunctions.computed_by_commuting_iff`
- Truth anchor: `D5/S0/Computability/GuardedRules/ComputedFunctions.floorMin`
- Dependency: [D5/S0/Computability/GuardedRules/Commutation](Commutation.md)
- Dependency: [D5/S0/Computability/GuardedRules/FiringSequences](FiringSequences.md)
- Dependency: [D5/S0/Computability/GuardedRules/ReducedSchedules](ReducedSchedules.md)
