# What the public record tells about the masked private words

## Abstract

Independent uniform masks are added to the private word of the ring cell at every tick, and the flux may depend on the public past and on auxiliary randomness. Then every private word after the start is uniform and independent of the public past, the public step made at n_t carries exactly d - b(n_t)(1 - H(1/4)) bits about it, no later record adds anything, and the information about different private words adds up.

**Theorem 1.1 (The mean of a function of a random variable).**

$$\begin{gathered}\forall S, B, [\operatorname{Fintype}(S)], [\operatorname{Fintype}(B)], \forall P : S \to \mathbb{R}, \forall X : S \to B, \forall \varphi : B \to \mathbb{R},\\{} \sum_{b \in B} \operatorname{pushforward}(X, P)(b) \varphi(b) = \sum_{\omega \in S} P(\omega) \varphi(X(\omega))\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.pushforward_mul_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The weight pushforward(X, P) gives to b the total weight P of the points with X = b; it is the law of X when P is a probability weight. Summing a function of the values of X against this law gives the weighted sum over the sample space. This is the change of variables formula for finite sums: the sample space is split into the sets on which X is constant.

**Definition 1.2 (The run with masks and feedback).**

$$\begin{gathered}\forall d \in \mathbb{N}, \forall \sigma : \operatorname{List}(\operatorname{Bits}(d)) \to \operatorname{Bits}(d), \forall \Delta : \mathbb{N} \to \operatorname{Word}(d), \forall s \in \operatorname{State}(d),\\{} \operatorname{maskedPlay}_{\sigma,\Delta}(s)(0) = ([s_{n}, s_{p}], s),\\{} \forall t \in \mathbb{N}, \forall h \in \operatorname{List}(\operatorname{Bits}(d)), \forall x \in \operatorname{State}(d), \operatorname{maskedPlay}_{\sigma,\Delta}(s)(t) = (h, x) \implies\\{} \operatorname{maskedPlay}_{\sigma,\Delta}(s)(t + 1) = ((\operatorname{maskedTick}_{\Delta(t),\sigma(h)}(x))_{n} :: h, \operatorname{maskedTick}_{\Delta(t),\sigma(h)}(x))\end{gathered}$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.maskedPlay` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The list of public words is kept as in a run without masks, the most recent word first. At the tick t the flux is computed from this list by the rule sigma, and the mask Delta(t) enters the private update.

**Definition 1.3 (The masked private words).**

$$\begin{gathered}\forall d \in \mathbb{N}, \forall u \in \operatorname{Word}(d), \forall \Delta : \mathbb{N} \to \operatorname{Word}(d), \operatorname{words}(u, \Delta)(0) = u \land\\{} (\forall t \in \mathbb{N}, \operatorname{words}(u, \Delta)(t + 1) = \operatorname{turn}(k \mapsto \operatorname{xor}(\operatorname{words}(u, \Delta)(t)(k), \Delta(t)(k))))\end{gathered}$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.words` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The private words do not depend on the public words or on the fluxes. The word at time t is written u_t.

**Definition 1.4 (The sample space).**

$$\forall \mathcal{A}, \forall d, T \in \mathbb{N}, \operatorname{Sample}(\mathcal{A}, d, T) = (\mathcal{A} \times \operatorname{State}(d)) \times (\operatorname{Fin}(T) \to \operatorname{Word}(d))$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.Sample` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A sample ((a, s), w) consists of the auxiliary randomness a, the initial state s and the masks w(0), ..., w(T - 1) of the first T ticks. The number T is called the horizon.

**Definition 1.5 (The masks of a sample at all times).**

$$\forall d, T \in \mathbb{N}, \forall w : \operatorname{Fin}(T) \to \operatorname{Word}(d), \forall t \in \mathbb{N}, \operatorname{masks}(w)(t) = \begin{cases}w(t) & t < T,\\{} 0 & \text{otherwise}\end{cases}$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.masks` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

After the horizon the masks are the word with the code 0 on every axis. The public words up to time T + 1 depend only on the first T masks.

**Definition 1.6 (The private word at time t).**

$$\forall \mathcal{A}, \forall d, T, t \in \mathbb{N}, \forall ((a, s), w) \in \operatorname{Sample}(\mathcal{A}, d, T), \operatorname{privateWord}_{t}((a, s), w) = \operatorname{words}(s_{u}, \operatorname{masks}(w))(t)$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.privateWord` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the random variable u_t.

**Definition 1.7 (The public word at time t).**

$$\begin{gathered}\forall \mathcal{A}, \forall d, T, t \in \mathbb{N}, \forall \sigma : \mathcal{A} \to \operatorname{List}(\operatorname{Bits}(d)) \to \operatorname{Bits}(d), \forall ((a, s), w) \in \operatorname{Sample}(\mathcal{A}, d, T),\\{} \operatorname{position}_{\sigma,t}((a, s), w) = (\operatorname{snd}(\operatorname{maskedPlay}_{\sigma(a),\operatorname{masks}(w)}(s)(t)))_{n}\end{gathered}$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.position` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the random variable n_t. For every value a of the auxiliary randomness sigma(a) is a rule that computes the next flux from the list of public words. With a finite horizon this is the most general way to choose fluxes from the public past and from randomness.

**Definition 1.8 (The flux at time t).**

$$\begin{gathered}\forall \mathcal{A}, \forall d, T, t \in \mathbb{N}, \forall \sigma : \mathcal{A} \to \operatorname{List}(\operatorname{Bits}(d)) \to \operatorname{Bits}(d), \forall ((a, s), w) \in \operatorname{Sample}(\mathcal{A}, d, T),\\{} \operatorname{flux}_{\sigma,t}((a, s), w) = \sigma(a)(\operatorname{fst}(\operatorname{maskedPlay}_{\sigma(a),\operatorname{masks}(w)}(s)(t)))\end{gathered}$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.flux` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the random variable E_t.

**Definition 1.9 (What the observer knows before the tick t).**

$$\begin{gathered}\forall \mathcal{A}, \mathcal{G}, \forall d, T, t \in \mathbb{N}, \forall g : \mathcal{A} \to \mathcal{G}, \forall \sigma : \mathcal{A} \to \operatorname{List}(\operatorname{Bits}(d)) \to \operatorname{Bits}(d), \forall ((a, s), w) \in \operatorname{Sample}(\mathcal{A}, d, T),\\{} \operatorname{publicPast}_{g,\sigma,t}((a, s), w) = ((g(a), s_{p}), (i \in \operatorname{Fin}(t + 1) \mapsto \operatorname{position}_{\sigma,i}((a, s), w)), (i \in \operatorname{Fin}(t + 1) \mapsto \operatorname{flux}_{\sigma,i}((a, s), w)))\end{gathered}$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.publicPast` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The observer knows a function g of the auxiliary randomness, the public words p, n_0, ..., n_t and the fluxes E_0, ..., E_t. If g is constant, the randomness stays hidden; if g is the identity, it is known.

**Definition 1.10 (The weight of a sample).**

$$\begin{gathered}\forall \mathcal{A}, \forall d, T \in \mathbb{N}, \forall \mu : \mathcal{A} \times \operatorname{State}(d) \to \mathbb{R}, \forall ((a, s), w) \in \operatorname{Sample}(\mathcal{A}, d, T),\\{} \operatorname{mass}_{\mu,T}((a, s), w) = \frac{\mu(a, s)}{(4^{d})^{T}}\end{gathered}$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.mass` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The auxiliary randomness and the initial state have an arbitrary joint weight mu. The masks are independent of them, independent of each other and uniform on the 4^d words.

**Theorem 1.11 (The recursion of the masked run).**

$$\begin{gathered}\forall \mathcal{A}, \forall d, T \in \mathbb{N},\\{} (\forall \sigma : \operatorname{List}(\operatorname{Bits}(d)) \to \operatorname{Bits}(d), \forall s \in \operatorname{State}(d), \forall t \in \mathbb{N}, \operatorname{maskedPlay}_{\sigma,0}(s)(t) = \operatorname{play}_{\operatorname{gates},\operatorname{turn},\sigma}(s)(t)) \land\\{} (\forall \sigma : \mathcal{A} \to \operatorname{List}(\operatorname{Bits}(d)) \to \operatorname{Bits}(d), \forall t \in \mathbb{N}, \forall \omega \in \operatorname{Sample}(\mathcal{A}, d, T),\\{} \operatorname{position}_{\sigma,t + 2}(\omega) = \operatorname{position}_{\sigma,t}(\omega) + \operatorname{gates}(\operatorname{privateWord}_{t + 1}(\omega))(\operatorname{position}_{\sigma,t + 1}(\omega)) + \operatorname{flux}_{\sigma,t + 1}(\omega))\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.masked_process` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With zero masks the masked run is the run of the ring cell, for every strategy. In general the public words satisfy n_(t+2) = n_t + F(n_(t+1), u_(t+1)) + E_(t+1), where u_(t+1) is the masked private word. So the observer, who knows n_t, n_(t+1) and the flux, learns from the next public word exactly the reading of u_(t+1).

**Definition 1.12 (The private history).**

$$\forall \mathcal{A}, \forall d, T \in \mathbb{N}, \forall \omega \in \operatorname{Sample}(\mathcal{A}, d, T), \forall i \in \operatorname{Fin}(T), \operatorname{privateHistory}(\omega)(i) = \operatorname{privateWord}_{i + 1}(\omega)$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.privateHistory` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The private words u_1, ..., u_T that are produced by the masks. The initial private word u_0 is not included, because its law is arbitrary.

**Theorem 1.13 (The law of a public step).**

$$\begin{gathered}\forall \mathcal{A}, \mathcal{G}, [\operatorname{Fintype}(\mathcal{A})], \forall d, T \in \mathbb{N}, [\operatorname{NeZero}(d)], \forall \mu : \mathcal{A} \times \operatorname{State}(d) \to \mathbb{R}, \forall g : \mathcal{A} \to \mathcal{G}, \forall \sigma : \mathcal{A} \to \operatorname{List}(\operatorname{Bits}(d)) \to \operatorname{Bits}(d),\\{} \sum_{\omega \in \operatorname{Sample}(\mathcal{A}, d, T)} \operatorname{mass}_{\mu,T}(\omega) = \sum_{x \in \mathcal{A} \times \operatorname{State}(d)} \mu(x) \land\\{} (\forall t \in \mathbb{N}, 1 \le t \implies t \le T \implies\\{} (\forall x, \forall u \in \operatorname{Word}(d), \operatorname{pushforward}(\omega' \mapsto (\operatorname{publicPast}_{g,\sigma,t}(\omega'), \operatorname{privateWord}_{t}(\omega')), \operatorname{mass}_{\mu,T})(x, u) = \frac{\operatorname{pushforward}(\operatorname{publicPast}_{g,\sigma,t}, \operatorname{mass}_{\mu,T})(x)}{4^{d}}) \land\\{} (\forall \omega \in \operatorname{Sample}(\mathcal{A}, d, T), \operatorname{pushforward}(\operatorname{publicPast}_{g,\sigma,t}, \operatorname{mass}_{\mu,T})(\operatorname{publicPast}_{g,\sigma,t}(\omega)) \neq 0 \implies\\{} (\forall v \in \operatorname{Bits}(d), \operatorname{conditional}(\operatorname{pushforward}(\omega' \mapsto (\operatorname{publicPast}_{g,\sigma,t}(\omega'), \operatorname{position}_{\sigma,t + 1}(\omega')), \operatorname{mass}_{\mu,T}))(\operatorname{publicPast}_{g,\sigma,t}(\omega))(v) =\\{} \frac{\operatorname{readingCount}(\operatorname{position}_{\sigma,t}(\omega), v - (\operatorname{position}_{\sigma,t - 1}(\omega) + \operatorname{flux}_{\sigma,t}(\omega)))}{4^{d}}) \land\\{} \operatorname{shannonEntropy}(\operatorname{conditional}(\operatorname{pushforward}(\omega' \mapsto (\operatorname{publicPast}_{g,\sigma,t}(\omega'), \operatorname{position}_{\sigma,t + 1}(\omega')), \operatorname{mass}_{\mu,T}))(\operatorname{publicPast}_{g,\sigma,t}(\omega))) =\\{} \operatorname{stepBits}(\operatorname{position}_{\sigma,t}(\omega)) \log 2))\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.public_step_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The weights of the samples add up to the total weight of mu. For every time t from 1 to T the joint law of the public past and of u_t is the law of the public past times the uniform law: the private word is uniform and independent of everything the observer knows. Given a value of the public past that has nonzero weight, the next public word is v with the conditional weight conditional(J)(x)(v), which is the joint weight J(x, v) divided by the total weight of x. The theorem evaluates it as the number of private words with the reading v - (n_(t-1) + E_t), divided by 4^d. Therefore the next public word has d - b(n_t)(1 - H(1/4)) bits of conditional entropy.

The word u_t is obtained from u_(t-1) by adding the mask of the tick t - 1 and rotating. The public past up to n_t and E_t depends on the auxiliary randomness, the initial state and the masks before that tick, but not on this mask. As the mask is uniform and independent of them, u_t is uniform given the past. The rest is the recursion of the masked run and the spectrum of the round function.

The hypothesis that the flux depends only on the public past and on the auxiliary randomness is essential. A flux that looks at the private word can cancel its reading.

**Theorem 1.14 (The posterior law of the private words).**

$$\begin{gathered}\forall \mathcal{A}, \mathcal{G}, [\operatorname{Fintype}(\mathcal{A})], \forall d, T \in \mathbb{N}, [\operatorname{NeZero}(d)], \forall \mu : \mathcal{A} \times \operatorname{State}(d) \to \mathbb{R}, \forall g : \mathcal{A} \to \mathcal{G}, \forall \sigma : \mathcal{A} \to \operatorname{List}(\operatorname{Bits}(d)) \to \operatorname{Bits}(d),\\{} (\forall t, t' \in \mathbb{N}, 1 \le t \implies t < t' \implies t' \le T + 1 \implies \forall \omega \in \operatorname{Sample}(\mathcal{A}, d, T),\\{} \operatorname{pushforward}(\operatorname{publicPast}_{g,\sigma,t'}, \operatorname{mass}_{\mu,T})(\operatorname{publicPast}_{g,\sigma,t'}(\omega)) \neq 0 \implies \forall u \in \operatorname{Word}(d),\\{} \operatorname{conditional}(\operatorname{pushforward}(\omega' \mapsto (\operatorname{publicPast}_{g,\sigma,t'}(\omega'), \operatorname{privateWord}_{t}(\omega')), \operatorname{mass}_{\mu,T}))(\operatorname{publicPast}_{g,\sigma,t'}(\omega))(u) =\\{} \begin{cases}\operatorname{readingCount}(\operatorname{position}_{\sigma,t}(\omega), \operatorname{gates}(\operatorname{privateWord}_{t}(\omega))(\operatorname{position}_{\sigma,t}(\omega)))^{-1} & \operatorname{gates}(u)(\operatorname{position}_{\sigma,t}(\omega)) = \operatorname{gates}(\operatorname{privateWord}_{t}(\omega))(\operatorname{position}_{\sigma,t}(\omega)),\\{} 0 & \text{otherwise}\end{cases}) \land\\{} (\forall \omega \in \operatorname{Sample}(\mathcal{A}, d, T), \operatorname{pushforward}(\operatorname{publicPast}_{g,\sigma,T + 1}, \operatorname{mass}_{\mu,T})(\operatorname{publicPast}_{g,\sigma,T + 1}(\omega)) \neq 0 \implies \forall w : \operatorname{Fin}(T) \to \operatorname{Word}(d),\\{} \operatorname{conditional}(\operatorname{pushforward}(\omega' \mapsto (\operatorname{publicPast}_{g,\sigma,T + 1}(\omega'), \operatorname{privateHistory}(\omega')), \operatorname{mass}_{\mu,T}))(\operatorname{publicPast}_{g,\sigma,T + 1}(\omega))(w) =\\{} \prod_{i \in \operatorname{Fin}(T)} \begin{cases}\operatorname{readingCount}(\operatorname{position}_{\sigma,i + 1}(\omega), \operatorname{gates}(\operatorname{privateWord}_{i + 1}(\omega))(\operatorname{position}_{\sigma,i + 1}(\omega)))^{-1} & \operatorname{gates}(w(i))(\operatorname{position}_{\sigma,i + 1}(\omega)) = \operatorname{gates}(\operatorname{privateWord}_{i + 1}(\omega))(\operatorname{position}_{\sigma,i + 1}(\omega)),\\{} 0 & \text{otherwise}\end{cases})\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.posterior_privateWords` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The observer looks at the public record up to a later time t'. Given this record, the private word u_t is uniform on the words whose reading at n_t is the observed one. The answer does not depend on t': everything that will ever be known about u_t is known one tick after it is used. Given the whole record up to time T + 1, the private words u_1, ..., u_T are independent, and each is uniform on the words with its observed reading.

For a fixed public record the fluxes and the readings at the times 1, ..., T are determined, and a sequence of private words is compatible with the record exactly if each word has the right reading. All compatible sequences belong to the same number of samples with the same weights, because masks and private words u_1, ..., u_T determine each other for a given start.

**Theorem 1.15 (The information about the private words).**

$$\begin{gathered}\forall \mathcal{A}, \mathcal{G}, [\operatorname{Fintype}(\mathcal{A})], [\operatorname{Fintype}(\mathcal{G})], \forall d, T \in \mathbb{N}, [\operatorname{NeZero}(d)], \forall \mu : \mathcal{A} \times \operatorname{State}(d) \to \mathbb{R}, \forall g : \mathcal{A} \to \mathcal{G}, \forall \sigma : \mathcal{A} \to \operatorname{List}(\operatorname{Bits}(d)) \to \operatorname{Bits}(d),\\{} (\forall t \in \mathbb{N}, 1 \le t \implies t \le T \implies\\{} \operatorname{conditionalEntropy}(\operatorname{pushforward}(\omega' \mapsto (\operatorname{publicPast}_{g,\sigma,t}(\omega'), \operatorname{position}_{\sigma,t + 1}(\omega')), \operatorname{mass}_{\mu,T})) = (\sum_{\omega \in \operatorname{Sample}(\mathcal{A}, d, T)} \operatorname{mass}_{\mu,T}(\omega) \operatorname{stepBits}(\operatorname{position}_{\sigma,t}(\omega))) \log 2) \land\\{} ((\forall x, 0 \le \mu(x)) \land \sum_{x \in \mathcal{A} \times \operatorname{State}(d)} \mu(x) = 1 \implies\\{} (\forall t, t' \in \mathbb{N}, 1 \le t \implies t < t' \implies t' \le T + 1 \implies\\{} \operatorname{mutualInformation}(\operatorname{pushforward}(\omega' \mapsto (\operatorname{publicPast}_{g,\sigma,t'}(\omega'), \operatorname{privateWord}_{t}(\omega')), \operatorname{mass}_{\mu,T})) = (\sum_{\omega \in \operatorname{Sample}(\mathcal{A}, d, T)} \operatorname{mass}_{\mu,T}(\omega) \operatorname{stepBits}(\operatorname{position}_{\sigma,t}(\omega))) \log 2) \land\\{} \operatorname{mutualInformation}(\operatorname{pushforward}(\omega' \mapsto (\operatorname{publicPast}_{g,\sigma,T + 1}(\omega'), \operatorname{privateHistory}(\omega')), \operatorname{mass}_{\mu,T})) = \sum_{t = 1}^{T} (\sum_{\omega \in \operatorname{Sample}(\mathcal{A}, d, T)} \operatorname{mass}_{\mu,T}(\omega) \operatorname{stepBits}(\operatorname{position}_{\sigma,t}(\omega))) \log 2)\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.information_privateWords` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The entropy of the public step made at time t, conditional on the public past, is the mean of d - b(n_t)(1 - H(1/4)) bits. For a probability weight mu this is also the mutual information between the public record up to any later time and the private word u_t, and the mutual information between the whole record and the private history u_1, ..., u_T is the sum of these means. Entropies and informations are computed with natural logarithms, hence the factor log 2.

The first clause averages the entropy of the conditional law over the public past. For the mutual information one compares the posterior law of the previous theorem with the uniform prior: the logarithm of the ratio is 2 d log 2 minus the logarithm of the multiplicity of the observed reading, and its mean is computed by the entropy of a reading. For the history the posterior and the prior are products, so the logarithms add.

## References

- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.Sample`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.flux`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.information_privateWords`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.maskedPlay`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.masked_process`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.masks`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.mass`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.position`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.posterior_privateWords`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.privateHistory`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.privateWord`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.publicPast`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.public_step_law`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.pushforward_mul_sum`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/MaskedInformation.words`
- Dependency: [D5/S3/Entropy/ConditionalEntropy](../../Entropy/ConditionalEntropy.md)
- Dependency: [D5/S3/Entropy/Forgetting/CapacityMonotone](../../Entropy/Forgetting/CapacityMonotone.md)
- Dependency: [D5/S3/Entropy/MutualInformation](../../Entropy/MutualInformation.md)
- Dependency: [D5/S3/ObserverMemory/FeistelCells/ReadingSpectrum](ReadingSpectrum.md)
- Dependency: [D5/S3/ObserverMemory/FeistelCells/ReadingTime](ReadingTime.md)
