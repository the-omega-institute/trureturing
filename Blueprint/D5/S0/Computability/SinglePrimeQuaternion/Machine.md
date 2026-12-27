# First-match machines on the Hurwitz order

## Abstract

A machine multiplies a Hurwitz quaternion by the first entry of a list that keeps the product integral; its running time obeys a recursion and is preserved by every step-by-step matching of two machines.

In the programming language FRACTRAN of John Conway a program is a list of fractions. A natural number is multiplied by the first fraction in the list for which the product is again a natural number, and this is repeated until no fraction applies. This page sets up the same rule for quaternions, which do not commute.

A rational quaternion is a sum $a+bi+cj+dk$ with rational coefficients, where $i^{2}=j^{2}=k^{2}=-1$ and $ij=k=-ji$. Its conjugate $\overline{x}$ has the opposite signs at $i$, $j$ and $k$, and its reduced norm $\operatorname{N}(x)=x\overline{x}=a^{2}+b^{2}+c^{2}+d^{2}$ is multiplicative.

The first part concerns arbitrary partial maps: a map $f$ sends a state either to a new state $\operatorname{some}(b)$ or to $\operatorname{none}$, which means that the process stops.

**Definition 1.1 (The state after several steps).**

$$\begin{aligned}&\forall (\alpha : \operatorname{Type})(f : \alpha \to \operatorname{Option}(\alpha))(n : \mathbb{N})(a : \alpha),\\&\quad \operatorname{run}_{f}(0, a)=\operatorname{some}(a)\\&\quad \land (f(a)=\operatorname{none} \Rightarrow \operatorname{run}_{f}(n+1, a)=\operatorname{none})\\&\quad \land (\forall (b : \alpha),\;f(a)=\operatorname{some}(b) \Rightarrow \operatorname{run}_{f}(n+1, a)=\operatorname{run}_{f}(n, b))\end{aligned}$$

*Formalization.* `D5/S0/Computability/SinglePrimeQuaternion/Machine.run` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The value is the state after $n$ steps from $a$, and it is $\operatorname{none}$ if the process has stopped before.

**Definition 1.2 (The number of steps).**

$$\begin{aligned}&\forall (\alpha : \operatorname{Type})(f : \alpha \to \operatorname{Option}(\alpha))(a : \alpha),\\&\quad \operatorname{time}(f, a)=\operatorname{sup}\{n \in \mathbb{N} \mid \operatorname{run}_{f}(n, a) \neq \operatorname{none}\} \in \mathbb{N} \cup \{\infty\}\end{aligned}$$

*Formalization.* `D5/S0/Computability/SinglePrimeQuaternion/Machine.haltingTime` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the exact number of steps that can be made from $a$. It is infinite when the process never stops.

**Theorem 1.3 (The recursion for the number of steps).**

$$\begin{aligned}&\forall (\alpha : \operatorname{Type})(f : \alpha \to \operatorname{Option}(\alpha))(a : \alpha),\\&\quad (f(a)=\operatorname{none} \Rightarrow \operatorname{time}(f, a)=0)\\&\quad \land (\forall (b : \alpha),\;f(a)=\operatorname{some}(b) \Rightarrow \operatorname{time}(f, a)=\operatorname{time}(f, b)+1)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/SinglePrimeQuaternion/Machine.haltingTime_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A state without successor has time zero. Otherwise the time is one more than the time of the next state, also when both are infinite.

Every nonempty initial piece of the run from $a$ is one step followed by an initial piece of the run from $b$, so the two suprema differ by one.

**Theorem 1.4 (Matched machines run equally long).**

$$\begin{aligned}&\forall (\alpha, \beta : \operatorname{Type})(f : \alpha \to \operatorname{Option}(\alpha))(g : \beta \to \operatorname{Option}(\beta))(R : \alpha \to \beta \to \operatorname{Prop}),\\&\quad (\forall (a : \alpha)(b : \beta),\;R(a, b) \Rightarrow \operatorname{Rel}_{R}(f(a), g(b))) \Rightarrow\\&\quad \forall (a : \alpha)(b : \beta),\;R(a, b) \Rightarrow\\&\quad \quad (\forall (n : \mathbb{N}),\;\operatorname{Rel}_{R}(\operatorname{run}_{f}(n, a), \operatorname{run}_{g}(n, b)))\\&\quad \quad \land \operatorname{time}(f, a)=\operatorname{time}(g, b)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/SinglePrimeQuaternion/Machine.haltingTime_congr` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The statement $\operatorname{Rel}_{R}(u, v)$ says that $u$ and $v$ are both $\operatorname{none}$, or that $u=\operatorname{some}(x)$ and $v=\operatorname{some}(y)$ with $R(x, y)$. The hypothesis is that related states either both stop or go to related states. Then this persists for the whole run, by induction on the number of steps, and in particular one process stops exactly when the other does.

The two state spaces may be quite different. This is how a machine on quaternions is later compared with a machine on pairs of integers.

The second part introduces the ring in which the quaternion machine runs, and the machine itself.

**Definition 1.5 (The Hurwitz order).**

$$\begin{aligned}&\mathcal{H}=\{a+bi+cj+dk \mid a, b, c, d \in \mathbb{Z}\}\\&\quad \cup \{(a+\frac{1}{2})+(b+\frac{1}{2})i+(c+\frac{1}{2})j+(d+\frac{1}{2})k \mid a, b, c, d \in \mathbb{Z}\}\end{aligned}$$

*Formalization.* `D5/S0/Computability/SinglePrimeQuaternion/Machine.hurwitz` (`✓ std3`).

*Citation.* John Voight (2021). *Quaternion Algebras*. DOI: [10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4). URL: <https://link.springer.com/book/10.1007/978-3-030-56694-4>.

*Commentary.*

The coefficients are all integers, or they are all halves of odd integers. The set is a ring; for instance $\frac{1}{2}(1+i+j+k)$ is a sixth root of unity.

**Definition 1.6 (Denominators that are powers of one prime).**

$$\begin{aligned}&\forall (p : \mathbb{N}),\;\mathcal{H}[1/p]=\{x \in \mathbb{H}(\mathbb{Q}) \mid \exists (s : \mathbb{N}),\;p^{s}x \in \mathcal{H}\}\end{aligned}$$

*Formalization.* `D5/S0/Computability/SinglePrimeQuaternion/Machine.hurwitzAway` (`✓ std3`).

*Citation.* John Voight (2021). *Quaternion Algebras*. DOI: [10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4). URL: <https://link.springer.com/book/10.1007/978-3-030-56694-4>.

*Commentary.*

These are the quaternions that a power of $p$ carries into the Hurwitz order. They also form a ring.

**Definition 1.7 (One step of the machine).**

$$\begin{aligned}&\forall (Q : \operatorname{List}(\mathbb{H}(\mathbb{Q})))(\psi : \mathbb{H}(\mathbb{Q})),\\&\quad ((\forall q \in Q,\;\neg (\psi q \in \mathcal{H})) \Rightarrow \operatorname{step}_{Q}(\psi)=\operatorname{none})\\&\quad \land (\forall (A, B : \operatorname{List}(\mathbb{H}(\mathbb{Q})))(q : \mathbb{H}(\mathbb{Q})),\;Q=A+[q]+B \land (\forall r \in A,\;\neg (\psi r \in \mathcal{H})) \land \psi q \in \mathcal{H}\\&\quad \quad \Rightarrow \operatorname{step}_{Q}(\psi)=\operatorname{some}(\psi q))\end{aligned}$$

*Formalization.* `D5/S0/Computability/SinglePrimeQuaternion/Machine.step` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* J. H. Conway (1987). *FRACTRAN: A Simple Universal Programming Language for Arithmetic*. DOI: [10.1007/978-1-4612-4808-8_2](https://doi.org/10.1007/978-1-4612-4808-8_2).

*Commentary.*

The plus sign joins lists. The state is multiplied on the right by the first entry of the program that keeps it in the Hurwitz order.

**Definition 1.8 (The height of a quaternion).**

$$\begin{aligned}&\forall (p : \mathbb{N})(x : \mathbb{H}(\mathbb{Q})),\;\operatorname{h}_{p}(x)=\operatorname{v}_{p}(\operatorname{N}(x))\end{aligned}$$

*Formalization.* `D5/S0/Computability/SinglePrimeQuaternion/Machine.height` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here $\operatorname{v}_{p}(r)$ is the exponent of the prime $p$ in the rational number $r$, and $\operatorname{v}_{p}(0)=0$.

**Definition 1.9 (Programs over one prime).**

$$\begin{aligned}&\forall (p : \mathbb{N})(Q : \operatorname{List}(\mathbb{H}(\mathbb{Q}))),\;\operatorname{Program}(p, Q) \Leftrightarrow\\&\quad \forall q \in Q,\;q \in \mathcal{H}[1/p] \land \exists (e : \mathbb{Z}),\;\operatorname{N}(q)=p^{e}\end{aligned}$$

*Formalization.* `D5/S0/Computability/SinglePrimeQuaternion/Machine.IsProgram` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every entry has denominators and a norm that involve only the prime $p$. A rule of norm $p^{e}$ changes the height of a nonzero state by $e$.

**Theorem 1.10 (A lattice basis of the Hurwitz order).**

$$\begin{aligned}&\forall (x : \mathbb{H}(\mathbb{Q})),\;x \in \mathcal{H} \Leftrightarrow\\&\quad \exists (n, a, b, c : \mathbb{Z}),\;x=\frac{n}{2}+(\frac{n}{2}+a)i+(\frac{n}{2}+b)j+(\frac{n}{2}+c)k\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/SinglePrimeQuaternion/Machine.mem_hurwitz_iff` (`✓ std3`). ∎

*Citation.* John Voight (2021). *Quaternion Algebras*. DOI: [10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4). URL: <https://link.springer.com/book/10.1007/978-3-030-56694-4>.

*Commentary.*

In other words, $\mathcal{H}$ consists of the integer combinations of $\frac{1}{2}(1+i+j+k)$, $i$, $j$ and $k$. An even $n$ gives integer coefficients and an odd $n$ gives halves of odd integers.

**Theorem 1.11 (Conjugates, norms and traces).**

$$\begin{aligned}&\forall (x : \mathbb{H}(\mathbb{Q})),\;x \in \mathcal{H} \Rightarrow\\&\quad \overline{x} \in \mathcal{H} \land (\exists (n : \mathbb{N}),\;\operatorname{N}(x)=n) \land \exists (t : \mathbb{Z}),\;2\operatorname{Re}(x)=t\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/SinglePrimeQuaternion/Machine.hurwitz_integral` (`✓ std3`). ∎

*Citation.* John Voight (2021). *Quaternion Algebras*. DOI: [10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4). URL: <https://link.springer.com/book/10.1007/978-3-030-56694-4>.

*Commentary.*

The order is closed under conjugation. The reduced norm of an element is a natural number and its reduced trace, which is twice the coefficient of $1$, is an integer.

In the coordinates of the previous theorem the norm is $n^{2}+n(a+b+c)+a^{2}+b^{2}+c^{2}$.

## References

- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/Machine.IsProgram`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/Machine.haltingTime`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/Machine.haltingTime_congr`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/Machine.haltingTime_eq`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/Machine.height`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/Machine.hurwitz`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/Machine.hurwitzAway`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/Machine.hurwitz_integral`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/Machine.mem_hurwitz_iff`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/Machine.run`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/Machine.step`
