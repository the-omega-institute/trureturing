# Quadratic running times at odd primes

## Abstract

At every odd prime two rules, one of norm one and one that lowers the height, can run for a number of steps that is quadratic in the height of the start.

A rational quaternion is a sum $a+bi+cj+dk$ with rational coefficients, where $i^{2}=j^{2}=k^{2}=-1$ and $ij=k=-ji$. Its conjugate $\overline{x}$ has the opposite signs at $i$, $j$ and $k$, and its reduced norm $\operatorname{N}(x)=x\overline{x}=a^{2}+b^{2}+c^{2}+d^{2}$ is multiplicative. The Hurwitz order $\mathcal{H}$ is the ring of quaternions whose four coefficients are all integers or all halves of odd integers.

A program is a finite list of quaternions. One step multiplies the current state on the right by the first entry of the list for which the product lies in $\mathcal{H}$, and the machine halts when no entry does. A program over a prime $p$ uses quaternions whose coefficients have only powers of $p$ in their denominators, up to the halves allowed in $\mathcal{H}$, and whose norms are powers of $p$. The height $\operatorname{h}_{p}(x)$ is the exponent of $p$ in $\operatorname{N}(x)$.

If every rule lowers the height, then a machine halts after at most as many steps as the height of its start. The programs on this page also use a rule of norm one, which leaves the height unchanged. From the starts considered here they halt, but no linear function of the height bounds the number of steps.

As in `D5/S0/Computability/SinglePrimeQuaternion/CounterReduction.SplitDatum`, the condition $\operatorname{Split}(p, r, \pi, \nu)$ says that $\pi$ is an element of $\mathcal{H}$ of norm $p^{r}$ with $r > 0$ whose reduced trace is prime to $p$, and that the unit $\nu$ satisfies $\pi\nu=\nu\overline{\pi}$.

**Theorem 1.1 (An exact quadratic running time).**

$$\begin{aligned}&\forall (p, r : \mathbb{N})(\pi, \nu : \mathbb{H}(\mathbb{Q})),\;\operatorname{Split}(p, r, \pi, \nu) \Rightarrow \operatorname{Prime}(p) \Rightarrow\\&\quad \forall (\varepsilon : \mathcal{H}^{\times})(u, w : \mathbb{N}),\\&\quad \quad \operatorname{Program}(p, [\frac{\overline{\pi}^{2}}{p^{r}}, \frac{\nu\overline{\pi}}{p^{r}}])\\&\quad \quad \land \operatorname{N}(\frac{\overline{\pi}^{2}}{p^{r}})=1 \land \operatorname{N}(\frac{\nu\overline{\pi}}{p^{r}})=p^{-r}\\&\quad \quad \land \operatorname{h}_{p}(\varepsilon\pi^{u}\overline{\pi}^{w})=r(u+w)\\&\quad \quad \land \operatorname{time}(\operatorname{step}_{[\frac{\overline{\pi}^{2}}{p^{r}}, \frac{\nu\overline{\pi}}{p^{r}}]}, \varepsilon\pi^{u}\overline{\pi}^{w})=u+\frac{(u+w)(u+w+1)}{2}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/SinglePrimeQuaternion/QuadraticTimes.haltingTime_quadratic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Read the state $\varepsilon\pi^{u}\overline{\pi}^{w}$ as a pair of counters $(u, w)$. The first rule equals $\pi^{-1}\overline{\pi}$ and moves one unit from the first counter to the second. The second rule equals $\nu\pi^{-1}$; it applies only when the first counter is empty, and it exchanges the counters and removes one unit.

Let $n=u+w$. After $u$ steps the counters are $(0, n)$. One exchange gives $(n-1, 0)$, and then $n-1$ transfers give $(0, n-1)$. So a round that starts with the total $m$ costs $m$ steps, and the rounds with $m=n, n-1$ and so on down to $1$ cost $\frac{1}{2}n(n+1)$ steps together.

Example. For $p=5$ and $\pi=1+2i$ the first rule is $\frac{1}{5}(-3-4i)$. The second rule is $\frac{1}{5}(j+2k)$ for $\nu=j$ and $\frac{1}{5}(-2j+k)$ for $\nu=k$. From $(1+2i)^{n}$ both programs halt after $\frac{1}{2}n(n+3)$ steps. This is two steps from $1+2i$ and five from $(1+2i)^{2}=-3+4i$.

**Theorem 1.2 (No linear bound at any odd prime).**

$$\begin{aligned}&\forall (p : \mathbb{N}),\;\operatorname{Prime}(p) \Rightarrow p \neq 2 \Rightarrow \exists (r : \mathbb{N})(q, s : \mathbb{H}(\mathbb{Q})),\\&\quad (r=1 \lor r=2) \land \operatorname{Program}(p, [q, s]) \land \operatorname{N}(q)=1 \land \operatorname{N}(s)=p^{-r}\\&\quad \land (\forall (n : \mathbb{N}),\;\exists \psi \in \mathcal{H},\;\psi \neq 0 \land \operatorname{h}_{p}(\psi)=rn \land \operatorname{time}(\operatorname{step}_{[q, s]}, \psi)=\frac{n(n+3)}{2})\\&\quad \land \forall (C : \mathbb{R}),\;\exists \psi \in \mathcal{H},\;\psi \neq 0 \land \exists (T : \mathbb{N}),\;\operatorname{time}(\operatorname{step}_{[q, s]}, \psi)=T \land C(1+\operatorname{h}_{p}(\psi)) < T\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/SinglePrimeQuaternion/QuadraticTimes.exists_program_without_linear_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The starts are the powers $\pi^{n}$. The last line says that for no constant $C$ is the halting time bounded by $C(1+\operatorname{h}_{p}(\psi))$.

Over the prime two the halting time is at most the height. There a program with a rule of norm one never halts.

## References

- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/CounterReduction.SplitDatum`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/QuadraticTimes.exists_program_without_linear_bound`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/QuadraticTimes.haltingTime_quadratic`
- Dependency: [D5/S0/Computability/SinglePrimeQuaternion/CounterReduction](CounterReduction.md)
