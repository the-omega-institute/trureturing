# Quaternion programs that run Collatz maps

## Abstract

Short quaternion programs at an odd prime carry out Collatz-type maps with a common slope, and two rules reach halting times that grow faster than any prescribed power of the height.

A rational quaternion is a sum $a+bi+cj+dk$ with rational coefficients, where $i^{2}=j^{2}=k^{2}=-1$ and $ij=k=-ji$. Its conjugate $\overline{x}$ has the opposite signs at $i$, $j$ and $k$, and its reduced norm $\operatorname{N}(x)=x\overline{x}=a^{2}+b^{2}+c^{2}+d^{2}$ is multiplicative. The Hurwitz order $\mathcal{H}$ is the ring of quaternions whose four coefficients are all integers or all halves of odd integers.

A program is a finite list of quaternions. One step multiplies the current state on the right by the first entry of the list for which the product lies in $\mathcal{H}$, and the machine halts when no entry does. A program over a prime $p$ uses quaternions whose coefficients have only powers of $p$ in their denominators, up to the halves allowed in $\mathcal{H}$, and whose norms are powers of $p$. The height $\operatorname{h}_{p}(x)$ is the exponent of $p$ in $\operatorname{N}(x)$.

A Collatz map writes $X=dm+c$ with a remainder $c < d$ and sends $X$ to a multiple of $m$ plus a number that depends on $c$. The classical one has $d=2$ and sends $2m$ to $m$ and $2m+1$ to $3m+2$. This page builds quaternion programs at every odd prime that carry out such maps, provided that the multiplier of $m$ is the same number $A$ for every remainder, and that stop at prescribed remainders.

Counting with exponents and first-match multiplication is the idea of John Conway's language FRACTRAN. There every counter is the exponent of its own prime. Here two counters are stored at one prime, as the exponents of a quaternion and of its conjugate.

As in `D5/S0/Computability/SinglePrimeQuaternion/CounterReduction.SplitDatum`, the condition $\operatorname{Split}(p, r, \pi, \nu)$ says that $\pi$ is an element of $\mathcal{H}$ of norm $p^{r}$ with $r > 0$ whose reduced trace is prime to $p$, and that the unit $\nu$ satisfies $\pi\nu=\nu\overline{\pi}$. A state $\varepsilon\pi^{u}\overline{\pi}^{w}$ with a unit $\varepsilon$ is a pair of counters $(u, w)$.

**Definition 1.1 (Collatz maps with a common slope).**

$$\begin{aligned}&\forall (d, A : \mathbb{N})(b : \mathbb{N} \to \mathbb{N})(X : \mathbb{N}),\;\operatorname{g}_{d,A,b}(X)=A\lfloor \frac{X}{d} \rfloor+b(X \operatorname{mod} d)\end{aligned}$$

*Formalization.* `D5/S0/Computability/SinglePrimeQuaternion/CollatzPrograms.collatzMap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The slope $A/d$ is the same for all remainders. The choice $d=2$, $A=3$, $b(0)=0$, $b(1)=2$ sends $2m$ to $3m$ and $2m+1$ to $3m+2$.

**Definition 1.2 (The program of a Collatz map).**

$$\begin{aligned}&\forall (\pi, \nu : \mathbb{H}(\mathbb{Q}))(d, A, \rho : \mathbb{N})(b : \mathbb{N} \to \mathbb{N}),\\&\quad \operatorname{collatz}(\pi, \nu, d, A, \rho, b)=[\pi^{-d}\overline{\pi}^{A}]+[\nu\pi^{b(d-1-t)}\overline{\pi}^{-(d-1-t)} \mid t \in \mathbb{N},\;t < d-\rho]\end{aligned}$$

*Formalization.* `D5/S0/Computability/SinglePrimeQuaternion/CollatzPrograms.collatzProgram` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* J. H. Conway (1987). *FRACTRAN: A Simple Universal Programming Language for Arithmetic*. DOI: [10.1007/978-1-4612-4808-8_2](https://doi.org/10.1007/978-1-4612-4808-8_2).

*Commentary.*

The plus sign joins two lists. The second list is written in the order $t=0$, $t=1$ and so on; it contains the rules $\nu\pi^{b(m)}\overline{\pi}^{-m}$ from $m=d-1$ down to $m=\rho$, and it is empty when $\rho \geq d$.

The first rule lowers the first counter by $d$ and raises the second by $A$. When fewer than $d$ units remain in the first counter, the rule for the remainder $m$ exchanges the counters, clears the remainder and adds $b(m)$. Remainders below $\rho$ have no rule, and the machine stops there.

**Theorem 1.3 (The exact running time).**

$$\begin{aligned}&\forall (p, r : \mathbb{N})(\pi, \nu : \mathbb{H}(\mathbb{Q})),\;\operatorname{Split}(p, r, \pi, \nu) \Rightarrow \operatorname{Prime}(p) \Rightarrow\\&\quad \forall (d : \mathbb{N}),\;0 < d \Rightarrow \forall (A, \rho : \mathbb{N})(b : \mathbb{N} \to \mathbb{N})(\varepsilon : \mathcal{H}^{\times})(X : \mathbb{N}),\\&\quad \quad \operatorname{Program}(p, \operatorname{collatz}(\pi, \nu, d, A, \rho, b))\\&\quad \quad \land \operatorname{N}(\pi^{-d}\overline{\pi}^{A})=p^{r(A-d)} \land (\forall (m : \mathbb{N}),\;\operatorname{N}(\nu\pi^{b(m)}\overline{\pi}^{-m})=p^{r(b(m)-m)})\\&\quad \quad \land (\operatorname{time}(\operatorname{step}_{\operatorname{collatz}(\pi, \nu, d, A, \rho, b)}, \varepsilon\pi^{X}) \neq \infty \Leftrightarrow \exists (n : \mathbb{N}),\;\operatorname{g}_{d,A,b}^{n}(X) \operatorname{mod} d < \rho)\\&\quad \quad \land \forall (n : \mathbb{N}),\;(\forall (t : \mathbb{N}),\;t < n \Rightarrow \rho \leq \operatorname{g}_{d,A,b}^{t}(X) \operatorname{mod} d) \Rightarrow \operatorname{g}_{d,A,b}^{n}(X) \operatorname{mod} d < \rho \Rightarrow\\&\quad \quad \quad \operatorname{time}(\operatorname{step}_{\operatorname{collatz}(\pi, \nu, d, A, \rho, b)}, \varepsilon\pi^{X})=\sum_{t=0}^{n-1}(\lfloor \frac{\operatorname{g}_{d,A,b}^{t}(X)}{d} \rfloor+1)+\lfloor \frac{\operatorname{g}_{d,A,b}^{n}(X)}{d} \rfloor\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/SinglePrimeQuaternion/CollatzPrograms.haltingTime_collatz` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The upper index $n$ on the map means $n$ applications. The machine halts exactly when the orbit of $X$ reaches a remainder below $\rho$. If this happens first at the term with index $n$, the last line gives the number of steps.

Start with the counters $(X, 0)$ and write $X=dm+c$ with $c < d$. The first rule applies $m$ times and leaves $(c, Am)$. If $c$ is at least $\rho$, one exchange gives $(Am+b(c), 0)$, which is the next term of the orbit. If $c$ is below $\rho$, no rule applies. Adding the steps of all rounds gives the sum.

Questions about orbits of these maps thus become questions about the halting of quaternion programs over any odd prime. For the map that sends $2m$ to $3m$ and $2m+1$ to $3m+2$ and for $\rho=0$ the machine never halts, because every remainder has a rule.

**Theorem 1.4 (Two rules with a running time of high degree).**

$$\begin{aligned}&\forall (p, r : \mathbb{N})(\pi, \nu : \mathbb{H}(\mathbb{Q})),\;\operatorname{Split}(p, r, \pi, \nu) \Rightarrow \operatorname{Prime}(p) \Rightarrow\\&\quad \forall (A : \mathbb{N}),\;\operatorname{Odd}(A) \Rightarrow \forall (\varepsilon : \mathcal{H}^{\times})(n : \mathbb{N}),\\&\quad \quad \operatorname{Program}(p, [\pi^{-2}\overline{\pi}^{A}, \nu\pi^{A-1}\overline{\pi}^{-1}])\\&\quad \quad \land \operatorname{N}(\pi^{-2}\overline{\pi}^{A})=p^{r(A-2)} \land \operatorname{N}(\nu\pi^{A-1}\overline{\pi}^{-1})=p^{r(A-2)}\\&\quad \quad \land \operatorname{h}_{p}(\varepsilon\pi^{2^{n}-1})=r(2^{n}-1)\\&\quad \quad \land \operatorname{time}(\operatorname{step}_{[\pi^{-2}\overline{\pi}^{A}, \nu\pi^{A-1}\overline{\pi}^{-1}]}, \varepsilon\pi^{2^{n}-1})=\sum_{j=0}^{n-1} A^{j}2^{n-1-j}+\frac{A^{n}-1}{2}\\&\quad \quad \land (3 \leq A \Rightarrow \sum_{j=0}^{n-1} A^{j}2^{n-1-j}=\frac{A^{n}-2^{n}}{A-2})\\&\quad \quad \land \frac{1}{2}((1+\frac{\operatorname{h}_{p}(\varepsilon\pi^{2^{n}-1})}{r})^{\log_{2}(A)}-1) \leq \sum_{j=0}^{n-1} A^{j}2^{n-1-j}+\frac{A^{n}-1}{2}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/SinglePrimeQuaternion/CollatzPrograms.haltingTime_power` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is the program of the map that sends $2m$ to $Am$ and $2m+1$ to $Am+A-1$, with a stop at even numbers. The number $2^{n}-1$ is odd, and after $j$ applications of the map it has become $A^{j}2^{n-j}-1$, which is odd until $j=n$. So the machine halts only after $n$ rounds.

The last line compares the number of steps with the height of the start. The exponent $\log_{2}(A)$ can be made as large as one likes. For $A=3$ and $p=5$ the program is $[\pi^{-2}\overline{\pi}^{3}, \nu\pi^{2}\overline{\pi}^{-1}]$ with $\pi=1+2i$; from $\pi^{3}$ it halts after nine steps.

**Theorem 1.5 (No common degree at any odd prime).**

$$\begin{aligned}&\forall (p : \mathbb{N}),\;\operatorname{Prime}(p) \Rightarrow p \neq 2 \Rightarrow \forall (\gamma : \mathbb{R}),\;\exists (q, s : \mathbb{H}(\mathbb{Q})),\\&\quad \operatorname{Program}(p, [q, s]) \land 0 < \operatorname{h}_{p}(q) \land 0 < \operatorname{h}_{p}(s)\\&\quad \land \forall (C : \mathbb{R}),\;\exists \psi \in \mathcal{H},\;\psi \neq 0 \land \exists (T : \mathbb{N}),\;\operatorname{time}(\operatorname{step}_{[q, s]}, \psi)=T \land C(1+\operatorname{h}_{p}(\psi))^{\gamma} < T\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/SinglePrimeQuaternion/CollatzPrograms.exists_program_exceeding_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every exponent there is a program of two rules whose finite halting times are not bounded by a constant times that power of the height. The program depends on the exponent. Whether the halting times of one fixed program can outgrow every polynomial in the height is not settled here.

Both rules raise the height. Over the prime two such a program never halts.

## References

- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/CollatzPrograms.collatzMap`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/CollatzPrograms.collatzProgram`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/CollatzPrograms.exists_program_exceeding_degree`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/CollatzPrograms.haltingTime_collatz`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/CollatzPrograms.haltingTime_power`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/CounterReduction.SplitDatum`
- Dependency: [D5/S0/Computability/SinglePrimeQuaternion/CounterReduction](CounterReduction.md)
