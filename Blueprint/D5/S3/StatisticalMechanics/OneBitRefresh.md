# A lower bound on logarithmic reward from finite reversible refreshes

## Abstract

Finitely many reversible refreshes guarantee a pointwise lower bound within any prescribed tolerance.

Let B be a finite nonempty alphabet with decidable equality and M = |B|. Take π : B → ℝ with π(b) > 0 everywhere and ∑ᵦ π(b) = 1. For any η > 0 we seek a positive number n of stages, a common finite duration T ≥ 0 and generators Hᵢ on B × Fin 1, indexed by i ∈ Fin n. Each generator has nonnegative off-diagonal rates, zero row sums and detailed balance with weights exp(−energy). In the formula pi, eta and phi stand for π, η and φ, and sum(B,pi) sums the law over B.

Let R be any finite type with decidable equality and X = B × R. Write P and E for arbitrary families of real transition entries on X × X and real energies on X, respectively, indexed by Fin (n+1). Stage zero is unrestricted. For each i ∈ Fin n require nonnegative entries at stage i+1 and Eᵢ₊₁(z) = Hᵢ.energy(z₁,0).

The physical row Pᵢ₊₁((x,u),(y,v)) equals the ((x,0),(y,0)) entry of exp(T Hᵢ.rates) when u = v and zero otherwise. Thus memory is preserved. For any φ : R → ℝ start with Wₙ(x,u) = −φ(u) and compute Wᵢ(z) = ∑w Pᵢ₊₁(z,w)(Eᵢ₊₁(w) − Eᵢ₊₁(z) + Wᵢ₊₁(w)) backwards.

**Theorem 1.1 (A uniform lower bound for the entire refresh tail).**

$$\forall B \in FiniteNonemptyDecidableTypes,\; \forall pi \in Fun\left(B, \mathbb{R}\right),\; \left(\forall b \in B,\; 0 < pi\left(b\right)\right) \Rightarrow \left(sum\left(B, pi\right) = 1 \Rightarrow \left(\forall eta \in \mathbb{R},\; 0 < eta \Rightarrow \left(\exists n \in \mathbb{N},\; \exists T \in \mathbb{R},\; \exists H \in Fun\left(Fin\left(n\right), Generator\left(Prod\left(B, Fin\left(1\right)\right)\right)\right),\; 0 < n \land \left(0 \le T \land \left(\forall R \in FiniteDecidableTypes,\; \forall P \in Fun\left(Fin\left(succ\left(n\right)\right), Fun\left(Prod\left(B, R\right), Fun\left(Prod\left(B, R\right), \mathbb{R}\right)\right)\right),\; \forall E \in Fun\left(Fin\left(succ\left(n\right)\right), Fun\left(Prod\left(B, R\right), \mathbb{R}\right)\right),\; \left(\forall i \in Fin\left(n\right),\; \forall z \in Prod\left(B, R\right),\; \forall w \in Prod\left(B, R\right),\; 0 \le P\left(succ\left(i\right), z, w\right)\right) \Rightarrow \left(\left(\forall i \in Fin\left(n\right),\; \forall z \in Prod\left(B, R\right),\; E\left(succ\left(i\right), z\right) = energy\left(H\left(i\right), pair\left(fst\left(z\right), 0\right)\right)\right) \Rightarrow \left(\left(\forall i \in Fin\left(n\right),\; \forall x \in B,\; \forall u \in R,\; \forall y \in B,\; \forall v \in R,\; P\left(succ\left(i\right), pair\left(x, u\right), pair\left(y, v\right)\right) = ite\left(u = v, entry\left(exp\left(smul\left(T, rates\left(H\left(i\right)\right)\right)\right), pair\left(x, 0\right), pair\left(y, 0\right)\right), 0\right)\right) \Rightarrow \left(\forall phi \in Fun\left(R, \mathbb{R}\right),\; \forall z \in Prod\left(B, R\right),\; sub\left(sub\left(add\left(log\left(card\left(B\right)\right), log\left(pi\left(fst\left(z\right)\right)\right)\right), eta\right), phi\left(snd\left(z\right)\right)\right) \le W\left(0, z\right)\right)\right)\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/OneBitRefresh.exists_refresh_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Interpolate pᵢ = (1 − i/n)π + (i/n)U towards U(b) = 1/M. Choose d > 0 below both endpoints coordinatewise. Every intermediate law retains this floor. Give stage i+1 energy −log pᵢ and rates Kᵢ − I, where every row of Kᵢ is pᵢ. Detailed balance holds. Idempotence gives the physical block row μ = e⁻ᵀδₓ + (1 − e⁻ᵀ)pᵢ.

Under pᵢ the mean of log pᵢ₊₁ − log pᵢ is −D(pᵢ‖pᵢ₊₁). Using log t ≤ t − 1 and ∑ᵦ(π(b) − U(b))² ≤ 2 bounds this divergence by 2/(n²d). Replacing pᵢ by μ costs at most 2e⁻ᵀ/(nd), since their ℓ¹ distance is at most 2e⁻ᵀ and each logarithmic increment has magnitude at most 1/(nd).

Set ε = 2/(n²d) + 2e⁻ᵀ/(nd). Backward induction gives Wᵢ(x,u) ≥ log M + log pᵢ(x) − (n−i)ε − φ(u), with equality at i = n. Choose n > 4/(ηd) and T = log n. Then nε = 4/(nd) < η. The same generators work for every incoming state, finite memory type, unrestricted stage-zero data and terminal potential. The bound concerns the refresh suffix alone.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/OneBitRefresh.exists_refresh_tail`
- Dependency: [D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation](FiniteStateWorkCapacityRefutation.md)
- Dependency: [D5/S3/StatisticalMechanics/OneBitImprovement](OneBitImprovement.md)
- Dependency: [D5/S3/StatisticalMechanics/OneBitTransport](OneBitTransport.md)
