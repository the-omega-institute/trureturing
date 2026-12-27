# The information per tick

## Abstract

On a ring with at least two axes the public step made at time 2 or later carries d(3 + H(1/4))/4 bits on average, exactly and for every flux rule, with or without feedback. Hence the public record shows exactly this number of bits of every private word from u_2 on, and the information per tick over T ticks differs from it by at most d(1 - H(1/4))/(4T).

**Theorem 1.1 (The mean information of a public step).**

$$\begin{gathered}\forall \mathcal{A}, [\operatorname{Fintype}(\mathcal{A})], \forall d, T \in \mathbb{N}, [\operatorname{NeZero}(d)], 2 \le d \implies \forall \mu : \mathcal{A} \times \operatorname{State}(d) \to \mathbb{R}, \forall \sigma : \mathcal{A} \to \operatorname{List}(\operatorname{Bits}(d)) \to \operatorname{Bits}(d),\\{} (\forall t \in \mathbb{N}, 2 \le t \implies t \le T + 1 \implies\\{} \sum_{\omega \in \operatorname{Sample}(\mathcal{A}, d, T)} \operatorname{mass}_{\mu,T}(\omega) \operatorname{stepBits}(\operatorname{position}_{\sigma,t}(\omega)) = (\sum_{x \in \mathcal{A} \times \operatorname{State}(d)} \mu(x)) \frac{d (3 + \operatorname{quarterEntropy})}{4}) \land\\{} (\forall t \in \mathbb{N}, 1 \le t \implies t \le T \implies\\{} \forall \varphi : (\mathcal{A} \times \operatorname{Bits}(d)) \times (\operatorname{Fin}(t + 1) \to \operatorname{Bits}(d)) \times (\operatorname{Fin}(t + 1) \to \operatorname{Bits}(d)) \to \mathbb{R},\\{} \sum_{\omega \in \operatorname{Sample}(\mathcal{A}, d, T)} \operatorname{mass}_{\mu,T}(\omega) \varphi(\operatorname{publicPast}_{\operatorname{id},\sigma,t}(\omega)) \operatorname{stepBits}(\operatorname{position}_{\sigma,t + 1}(\omega)) =\\{} (\sum_{\omega \in \operatorname{Sample}(\mathcal{A}, d, T)} \operatorname{mass}_{\mu,T}(\omega) \varphi(\operatorname{publicPast}_{\operatorname{id},\sigma,t}(\omega))) \frac{d (3 + \operatorname{quarterEntropy})}{4})\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/InformationRate.mean_stepBits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The flux at time t may be any function of the public words up to time t and of auxiliary randomness. The masks are uniform and independent of each other, of the initial state and of the auxiliary randomness, whose joint weight mu is arbitrary. For the times t = 2, ..., T + 1 the mean of d - b(n_t)(1 - H(1/4)) is exactly d(3 + H(1/4))/4 times the total weight of mu. The second clause says that this holds conditionally on the public past: multiplying by any function phi of the public past up to time t and of the auxiliary randomness changes the mean at time t + 1 only by the mean of phi. The words n_0 and n_1 are not covered, because no mask has acted on them and their law is given by mu.

Fix the public past up to time t. Then n_(t+1) = c + F(n_t, u_t) with the known word c = n_(t-1) + E_t, and u_t is uniform. The bit of n_(t+1) on the axis k is 1 with probability 1/2 + e_k, where e_k is 1/4 or -1/4 if n_t(k + 1) = 1 and n_t(k + 2) = 0, and e_k = 0 otherwise. If e_k is not zero, then n_t(k + 2) = 0 and therefore e_(k+1) = 0. The axes k and k + 1 are different for d >= 2, so their codes are independent, and the axis k starts a block 10 with probability (1/2 + e_k)(1/2 - e_(k+1)) = 1/4 + (e_k - e_(k+1))/2. The sum over the ring telescopes to d/4. So the mean of b(n_(t+1)) is d/4 for every value of the public past, and the flux, which only changes c, has no influence on it.

The hypothesis d >= 2 is needed. A ring with one axis has no block 10, so every step carries one bit there, and (3 + H(1/4))/4 is smaller than 1.

**Theorem 1.2 (The information per tick about the private words).**

$$\begin{gathered}\forall \mathcal{A}, \mathcal{G}, [\operatorname{Fintype}(\mathcal{A})], [\operatorname{Fintype}(\mathcal{G})], \forall d, T \in \mathbb{N}, [\operatorname{NeZero}(d)], 2 \le d \implies \forall \mu : \mathcal{A} \times \operatorname{State}(d) \to \mathbb{R},\\{} (\forall x, 0 \le \mu(x)) \land \sum_{x \in \mathcal{A} \times \operatorname{State}(d)} \mu(x) = 1 \implies\\{} \forall g : \mathcal{A} \to \mathcal{G}, \forall \sigma : \mathcal{A} \to \operatorname{List}(\operatorname{Bits}(d)) \to \operatorname{Bits}(d),\\{} (\forall t, t' \in \mathbb{N}, 2 \le t \implies t < t' \implies t' \le T + 1 \implies\\{} \operatorname{mutualInformation}(\operatorname{pushforward}(\omega \mapsto (\operatorname{publicPast}_{g,\sigma,t'}(\omega), \operatorname{privateWord}_{t}(\omega)), \operatorname{mass}_{\mu,T})) = \frac{d (3 + \operatorname{quarterEntropy})}{4} \log 2) \land\\{} (1 \le T \implies\\{} \operatorname{mutualInformation}(\operatorname{pushforward}(\omega \mapsto (\operatorname{publicPast}_{g,\sigma,T + 1}(\omega), \operatorname{privateHistory}(\omega)), \operatorname{mass}_{\mu,T})) = ((\sum_{\omega \in \operatorname{Sample}(\mathcal{A}, d, T)} \operatorname{mass}_{\mu,T}(\omega) \operatorname{stepBits}(\operatorname{position}_{\sigma,1}(\omega))) + (T - 1) \frac{d (3 + \operatorname{quarterEntropy})}{4}) \log 2 \land\\{} \lvert \frac{\operatorname{mutualInformation}(\operatorname{pushforward}(\omega \mapsto (\operatorname{publicPast}_{g,\sigma,T + 1}(\omega), \operatorname{privateHistory}(\omega)), \operatorname{mass}_{\mu,T}))}{T \log 2} - \frac{d (3 + \operatorname{quarterEntropy})}{4} \rvert \le \frac{d (1 - \operatorname{quarterEntropy})}{4 T})\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/InformationRate.information_per_tick` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let mu be a probability weight and let g be the part of the auxiliary randomness that the observer sees. For 2 <= t < t' <= T + 1 the public record up to time t' has exactly d(3 + H(1/4))/4 bits of mutual information with the private word u_t. For T >= 1 the record up to time T + 1 has the mean of d - b(n_1)(1 - H(1/4)) plus T - 1 times d(3 + H(1/4))/4 bits of mutual information with the private history u_1, ..., u_T. Divided by T, this differs from d(3 + H(1/4))/4 by at most d(1 - H(1/4))/(4T). The bound involves neither the flux rule nor mu nor g. So the information per tick tends to d(3 + H(1/4))/4 bits as T grows, uniformly in all these data, which may also change with T. Mutual informations are computed with natural logarithms, hence the factor log 2.

By the theorem on the information about the private words, u_t contributes the mean of d - b(n_t)(1 - H(1/4)), and the previous theorem evaluates this mean for t >= 2. For t = 1 one uses that the blocks 10 of n_1 are disjoint pairs of adjacent axes. So b(n_1) lies between 0 and d/2, and its mean differs from d/4 by at most d/4. The bound is attained when the initial data give n_1 = 0 with probability 1.

A private word has 2 d bits. For three axes the record shows 3(3 + H(1/4))/4 = 15/4 - (9/16) log_2 3 of the six bits of every private word from u_2 on, which is about 2.858459 bits. A flux with feedback can neither raise nor lower this number.

## References

- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/InformationRate.information_per_tick`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/InformationRate.mean_stepBits`
- Dependency: [D5/S3/ObserverMemory/FeistelCells/MaskedInformation](MaskedInformation.md)
