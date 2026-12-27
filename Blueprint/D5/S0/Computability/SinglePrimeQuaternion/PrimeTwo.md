# Quaternion programs over the prime two

## Abstract

Over the prime two a rule applies exactly when the heights add up to a nonnegative number, so halting depends only on the norms of the rules and can be decided.

A rational quaternion is a sum $a+bi+cj+dk$ with rational coefficients, where $i^{2}=j^{2}=k^{2}=-1$ and $ij=k=-ji$. Its conjugate $\overline{x}$ has the opposite signs at $i$, $j$ and $k$, and its reduced norm $\operatorname{N}(x)=x\overline{x}=a^{2}+b^{2}+c^{2}+d^{2}$ is multiplicative. The Hurwitz order $\mathcal{H}$ is the ring of quaternions whose four coefficients are all integers or all halves of odd integers.

A program is a finite list of quaternions. One step multiplies the current state on the right by the first entry of the list for which the product lies in $\mathcal{H}$, and the machine halts when no entry does. A program over a prime $p$ uses quaternions whose coefficients have only powers of $p$ in their denominators, up to the halves allowed in $\mathcal{H}$, and whose norms are powers of $p$. The height $\operatorname{h}_{p}(x)$ is the exponent of $p$ in $\operatorname{N}(x)$.

At $p=2$ the machine is simple. The reason is that a quaternion with powers of two in the denominators is recognized as integral by its norm alone.

**Theorem 1.1 (Integrality is visible in the norm).**

$$\begin{aligned}&\forall (x : \mathbb{H}(\mathbb{Q})),\;x \in \mathcal{H}[1/2] \Rightarrow\\&\quad (x \in \mathcal{H} \Leftrightarrow \exists (n : \mathbb{Z}),\;\operatorname{N}(x)=n)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/SinglePrimeQuaternion/PrimeTwo.mem_hurwitz_iff_normSq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose that $2x$ lies in $\mathcal{H}$ and that the norm of $x$ is an integer. Then the norm of $2x$ is divisible by four, and a look at the coefficients modulo four shows that $x$ itself lies in $\mathcal{H}$. Repeating this removes every power of two from the denominator.

The analogous statement fails at every odd prime. At $p=5$ the quaternion $\frac{1}{5}(3+4i)$ has norm one but is not in $\mathcal{H}$.

**Theorem 1.2 (Halting over the prime two).**

$$\begin{aligned}&\forall (Q : \operatorname{List}(\mathbb{H}(\mathbb{Q}))),\;\operatorname{Program}(2, Q) \Rightarrow \forall (\psi : \mathbb{H}(\mathbb{Q})),\;\psi \in \mathcal{H} \Rightarrow \psi \neq 0 \Rightarrow\\&\quad (\forall q \in Q,\;\psi q \in \mathcal{H} \Leftrightarrow 0 \leq \operatorname{h}_{2}(\psi)+\operatorname{h}_{2}(q))\\&\quad \land (\operatorname{time}(\operatorname{step}_{Q}, \psi) \neq \infty \Leftrightarrow \forall q \in Q,\;\operatorname{h}_{2}(q) < 0)\\&\quad \land (\operatorname{time}(\operatorname{step}_{Q}, \psi) \neq \infty \Rightarrow \operatorname{time}(\operatorname{step}_{Q}, \psi) \leq \operatorname{max}(\operatorname{h}_{2}(\psi), 0))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/SinglePrimeQuaternion/PrimeTwo.haltingTime_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A rule applies exactly when the height of the state is large enough to pay for it. If every rule lowers the height, then the machine halts after at most as many steps as the height of the start. If some rule does not lower the height, then that rule always applies, so the machine never halts.

The height of a nonzero element of $\mathcal{H}$ is never negative, so the maximum in the last line is the height itself.

Whether the machine halts therefore does not depend on the start, and a halting time is at most linear in the height. Both statements fail at odd primes.

**Definition 1.3 (Integer data for dyadic quaternions).**

$$\begin{aligned}&\forall (a, b, c, d : \mathbb{Z})(s : \mathbb{N}),\;\operatorname{dyadic}((a, b, c, d), s)=\frac{a+bi+cj+dk}{2^{s}}\end{aligned}$$

*Formalization.* `D5/S0/Computability/SinglePrimeQuaternion/PrimeTwo.dyadic` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Four integers and an exponent describe a quaternion with powers of two in the denominators.

**Theorem 1.4 (Halting can be decided over the prime two).**

$$\begin{aligned}&(\forall x \in \mathcal{H}[1/2],\;\exists (d : \mathbb{Z}^{4} \times \mathbb{N}),\;\operatorname{dyadic}(d)=x)\\&\land \exists (f : \operatorname{List}(\mathbb{Z}^{4} \times \mathbb{N}) \to \{\operatorname{true}, \operatorname{false}\}),\;\operatorname{Computable}(f) \land\\&\quad \forall (L : \operatorname{List}(\mathbb{Z}^{4} \times \mathbb{N})),\;\operatorname{Program}(2, \operatorname{dyadic}(L)) \Rightarrow \forall \psi \in \mathcal{H},\;\psi \neq 0 \Rightarrow\\&\quad \quad (f(L)=\operatorname{true} \Leftrightarrow \operatorname{time}(\operatorname{step}_{\operatorname{dyadic}(L)}, \psi) \neq \infty)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/SinglePrimeQuaternion/PrimeTwo.exists_computable_halting_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $\operatorname{dyadic}(L)$ is the list of the quaternions described by the entries of $L$. One computable function reads the integer data of a program and answers whether the machine halts, for every nonzero start at once.

For one rule $((a, b, c, d), s)$ the question is whether $a^{2}+b^{2}+c^{2}+d^{2} < 4^{s}$, because the norm is a power of two. The function checks this for every entry.

## References

- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/PrimeTwo.dyadic`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/PrimeTwo.exists_computable_halting_two`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/PrimeTwo.haltingTime_two`
- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/PrimeTwo.mem_hurwitz_iff_normSq`
- Dependency: [D5/S0/Computability/SinglePrimeQuaternion/Machine](Machine.md)
