# Two counters inside the quaternion machine

## Abstract

At an odd prime the powers of one quaternion and of its conjugate act as two counters, and a unit that exchanges the two exchanges the counters.

A rational quaternion is a sum $a+bi+cj+dk$ with rational coefficients, where $i^{2}=j^{2}=k^{2}=-1$ and $ij=k=-ji$. Its conjugate $\overline{x}$ has the opposite signs at $i$, $j$ and $k$, and its reduced norm $\operatorname{N}(x)=x\overline{x}=a^{2}+b^{2}+c^{2}+d^{2}$ is multiplicative. The Hurwitz order $\mathcal{H}$ is the ring of quaternions whose four coefficients are all integers or all halves of odd integers.

A program is a finite list of quaternions. One step multiplies the current state on the right by the first entry of the list for which the product lies in $\mathcal{H}$, and the machine halts when no entry does. A program over a prime $p$ uses quaternions whose coefficients have only powers of $p$ in their denominators, up to the halves allowed in $\mathcal{H}$, and whose norms are powers of $p$. The height $\operatorname{h}_{p}(x)$ is the exponent of $p$ in $\operatorname{N}(x)$.

At an odd prime $p$ there is an element $\pi$ of $\mathcal{H}$ whose norm is a power $p^{r}$ and for which no power of $\pi$ or of $\overline{\pi}$ is divisible by $p$. The state $\pi^{u}\overline{\pi}^{w}$ then stores two numbers $u$ and $w$ that cannot be traded for each other.

**Definition 1.1 (A split element with an exchanging unit).**

$$\begin{aligned}&\forall (p, r : \mathbb{N})(\pi, \nu : \mathbb{H}(\mathbb{Q})),\;\operatorname{Split}(p, r, \pi, \nu) \Leftrightarrow\\&\quad 0 < r \land \pi \in \mathcal{H} \land \operatorname{N}(\pi)=p^{r} \land (\forall (n : \mathbb{Z}),\;2\operatorname{Re}(\pi) \neq pn)\\&\quad \land \nu \in \mathcal{H} \land \operatorname{N}(\nu)=1 \land \pi\nu=\nu\overline{\pi}\end{aligned}$$

*Formalization.* `D5/S0/Computability/SinglePrimeQuaternion/CounterReduction.SplitDatum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The reduced trace $2\operatorname{Re}(\pi)$ is not a multiple of $p$. The unit $\nu$ carries $\pi$ to its conjugate.

**Theorem 1.2 (Split elements from three squares).**

$$\begin{aligned}&\forall (p, r : \mathbb{N}),\;\operatorname{Prime}(p) \Rightarrow p \neq 2 \Rightarrow 0 < r \Rightarrow \forall (a_{0}, a_{1}, a_{2} : \mathbb{Z}),\\&\quad a_{0}^{2}+a_{1}^{2}+a_{2}^{2}=p^{r} \Rightarrow \neg (p \mid a_{0}) \Rightarrow \forall (\nu : \mathbb{H}(\mathbb{Q})),\\&\quad ((\nu=i \land a_{1}=0) \lor (\nu=j \land a_{2}=0) \lor \nu=k) \Rightarrow \operatorname{Split}(p, r, a_{0}+a_{1}i+a_{2}j, \nu)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/SinglePrimeQuaternion/CounterReduction.splitDatum_of_coords` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unit $k$ anticommutes with $i$ and $j$, so it exchanges $a_{0}+a_{1}i+a_{2}j$ and its conjugate. If $a_{1}$ or $a_{2}$ is zero, then $i$ or $j$ does the same.

For $p=5$ one may take $\pi=1+2i$ with $\nu=k$ or with $\nu=j$.

**Theorem 1.3 (Split elements exist at every odd prime).**

$$\begin{aligned}&\forall (p : \mathbb{N}),\;\operatorname{Prime}(p) \Rightarrow p \neq 2 \Rightarrow \exists (a_{0}, a_{1}, a_{2} : \mathbb{Z})(r : \mathbb{N}),\\&\quad (r=1 \lor r=2) \land a_{0}^{2}+a_{1}^{2}+a_{2}^{2}=p^{r} \land \neg (p \mid a_{0}) \land \neg (a_{1}=0 \land a_{2}=0)\\&\quad \land \operatorname{Split}(p, r, a_{0}+a_{1}i+a_{2}j, k)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/SinglePrimeQuaternion/CounterReduction.exists_splitDatum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If $p$ is a sum of two squares, $r=1$ works. Otherwise write $p$ as a sum of four squares $x^{2}+y^{2}+z^{2}+t^{2}$. Then $p^{2}$ is the sum of the three squares of $x^{2}+y^{2}-z^{2}-t^{2}$, $2(xz+yt)$ and $2(yz-xt)$. The first of these numbers equals $2(x^{2}+y^{2})-p$. It is prime to $p$, because $x^{2}+y^{2}$ lies strictly between zero and $p$ when $p$ is not a sum of two squares. For example $7^{2}=3^{2}+6^{2}+2^{2}$, although $7$ itself is not a sum of three squares.

**Theorem 1.4 (Integral products of powers).**

$$\begin{aligned}&\forall (p, r : \mathbb{N})(\pi, \nu : \mathbb{H}(\mathbb{Q})),\;\operatorname{Split}(p, r, \pi, \nu) \Rightarrow \operatorname{Prime}(p) \Rightarrow\\&\quad \forall (s, t : \mathbb{Z}),\;\pi^{s}\overline{\pi}^{t} \in \mathcal{H} \Leftrightarrow 0 \leq s \land 0 \leq t\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/SinglePrimeQuaternion/CounterReduction.splitDatum_mem_hurwitz_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Since $\pi\overline{\pi}=p^{r}$, a negative exponent of $\pi$ can be replaced by division by a power of $p$ and a positive exponent of $\overline{\pi}$. The theorem says that such a division never succeeds. Modulo $p$ one has $\pi^{2}=t\pi$, where $t$ is the reduced trace, so no power of $\pi$ is divisible by $p$.

The norm does not see this: $\pi^{-1}\overline{\pi}$ has norm one and is not integral. Here odd primes differ from the prime two.

**Definition 1.5 (A rule on two counters).**

$$\begin{aligned}&\forall (u, w, a, b : \mathbb{Z}),\\&\quad \operatorname{move}((u, w), (\operatorname{false}, a, b))=(u+a, w+b)\\&\quad \land \operatorname{move}((u, w), (\operatorname{true}, a, b))=(w+a, u+b)\end{aligned}$$

*Formalization.* `D5/S0/Computability/SinglePrimeQuaternion/CounterReduction.counterMove` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The flag says whether the counters are exchanged before the two integers are added.

**Definition 1.6 (One step on two counters).**

$$\begin{aligned}&\forall (L : \operatorname{List}(\{\operatorname{true}, \operatorname{false}\} \times \mathbb{Z} \times \mathbb{Z}))(x : \mathbb{Z} \times \mathbb{Z}),\\&\quad ((\forall c \in L,\;\neg (0 \leq \operatorname{move}(x, c))) \Rightarrow \operatorname{counter}_{L}(x)=\operatorname{none})\\&\quad \land (\forall (A, B : \operatorname{List}(\{\operatorname{true}, \operatorname{false}\} \times \mathbb{Z} \times \mathbb{Z}))(c : \{\operatorname{true}, \operatorname{false}\} \times \mathbb{Z} \times \mathbb{Z}),\\&\quad \quad L=A+[c]+B \land (\forall r \in A,\;\neg (0 \leq \operatorname{move}(x, r))) \land 0 \leq \operatorname{move}(x, c)\\&\quad \quad \Rightarrow \operatorname{counter}_{L}(x)=\operatorname{some}(\operatorname{move}(x, c)))\end{aligned}$$

*Formalization.* `D5/S0/Computability/SinglePrimeQuaternion/CounterReduction.counterStep` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The inequality $0 \leq (u, w)$ means that both numbers are nonnegative, and the plus sign joins lists. The first rule that keeps both counters nonnegative is applied.

**Definition 1.7 (The quaternion of a counter rule).**

$$\begin{aligned}&\forall (\pi, \nu : \mathbb{H}(\mathbb{Q}))(a, b : \mathbb{Z}),\\&\quad \operatorname{rule}_{\pi,\nu}(\operatorname{false}, a, b)=\pi^{a}\overline{\pi}^{b} \land \operatorname{rule}_{\pi,\nu}(\operatorname{true}, a, b)=\nu\pi^{a}\overline{\pi}^{b}\end{aligned}$$

*Formalization.* `D5/S0/Computability/SinglePrimeQuaternion/CounterReduction.ruleOf` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Multiplying by $\nu$ exchanges the two counters, because $\pi^{u}\overline{\pi}^{w}\nu=\nu\pi^{w}\overline{\pi}^{u}$.

**Theorem 1.8 (The two machines run in step).**

$$\begin{aligned}&\forall (p, r : \mathbb{N})(\pi, \nu : \mathbb{H}(\mathbb{Q})),\;\operatorname{Split}(p, r, \pi, \nu) \Rightarrow \operatorname{Prime}(p) \Rightarrow\\&\quad \forall (L : \operatorname{List}(\{\operatorname{true}, \operatorname{false}\} \times \mathbb{Z} \times \mathbb{Z}))(\varepsilon : \mathcal{H}^{\times})(u, w : \mathbb{N}),\\&\quad \quad \operatorname{Program}(p, \operatorname{rule}_{\pi,\nu}(L))\\&\quad \quad \land (\forall (c : \{\operatorname{true}, \operatorname{false}\})(a, b : \mathbb{Z}),\;\operatorname{N}(\operatorname{rule}_{\pi,\nu}(c, a, b))=p^{r(a+b)})\\&\quad \quad \land \operatorname{h}_{p}(\varepsilon\pi^{u}\overline{\pi}^{w})=r(u+w)\\&\quad \quad \land \operatorname{time}(\operatorname{step}_{\operatorname{rule}_{\pi,\nu}(L)}, \varepsilon\pi^{u}\overline{\pi}^{w})=\operatorname{time}(\operatorname{counter}_{L}, (u, w))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/SinglePrimeQuaternion/CounterReduction.haltingTime_eq_counter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $\mathcal{H}^{\times}$ is the group of units of $\mathcal{H}$, and $\operatorname{rule}_{\pi,\nu}(L)$ is the list of the quaternions of the rules in $L$. The quaternion machine started at $\varepsilon\pi^{u}\overline{\pi}^{w}$ makes exactly as many steps as the counter machine started at $(u, w)$.

A state is a unit times $\pi^{u}\overline{\pi}^{w}$. Multiplication by the quaternion of a rule gives a unit times the product of powers for the new pair, and by the previous theorem the product lies in $\mathcal{H}$ exactly when both new counters are nonnegative. So the two machines always choose the same rule.

## References

- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/CounterReduction.SplitDatum`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/CounterReduction.counterMove`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/CounterReduction.counterStep`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/CounterReduction.exists_splitDatum`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/CounterReduction.haltingTime_eq_counter`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/CounterReduction.ruleOf`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/CounterReduction.splitDatum_mem_hurwitz_iff`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/CounterReduction.splitDatum_of_coords`
- Dependency: [D5/S0/Computability/SinglePrimeQuaternion/Machine](Machine.md)
