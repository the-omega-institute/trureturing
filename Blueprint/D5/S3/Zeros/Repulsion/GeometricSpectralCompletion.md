# Target-Avoiding Geometric Spectral Completion

## Abstract

An infinite abstract spectral completion with prescribed mass and a uniform strict cutoff tail.

Use squared positive ordinates s(n). The critical-line conjugate pair 1/2 plus or minus i*sqrt(s(n)) has first-Li mass 1/(s(n)+1/4) and reciprocal square mass 2/(s(n)+1/4) when both points are simple. For a real cutoff K, let g(K,n) equal 2/(s(n)+1/4) if K<s(n), and zero otherwise. The notation g(K) denotes the sequence n mapped to g(K,n).

**Theorem 1.1 (One support realizes all conditions simultaneously).**

$$\forall r\in \mathbb{R}, \forall H\in \mathbb{R}, \forall b\in \mathbb{R}, \forall N\in \mathbb{N}, (0<r\land 0\le H\land 2\le N\land \frac{r}{N}<\frac{1}{H+\frac{1}{4}})\Rightarrow \exists s:\mathbb{N}\to \mathbb{R}, (\forall n\in \mathbb{N}, H<s(n)\land s(n)\neq b)\land StrictMono(s)\land (\forall X\in \mathbb{R}, Finite(\{n\in \mathbb{N}\mid s(n)\le X\}))\land HasSum(n\mapsto \frac{1}{s(n)+\frac{1}{4}}, r)\land \forall K\in \mathbb{R}, 0<K\Rightarrow Summable(g(K))\land \sum_{n=0}^{\infty} g(K, n)<\frac{2(N+1)}{K+\frac{1}{4}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/Repulsion/GeometricSpectralCompletion.exists_completion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For D=N or N+1, put a(n)=r/D*((D-1)/D)^n and s(n)=1/a(n)-1/4. The weights are positive, strictly decreasing, tend to zero and have sum exactly r. The initial-weight bound puts every squared ordinate strictly above H. Consequently the squared ordinates strictly increase and every bounded head is finite.

The two weight ranges are disjoint. Indeed, write M=N+1. An equality between their normalized weights would give (M-1)^i*N^(j+1)=(N-1)^j*M^(i+1). If N is odd the left side is odd and the right side even; if N is even the left side is even and the right side odd. Hence one entire squared-ordinate sequence avoids the prescribed real target b. No positivity assumption on b is required.

For each K>0 choose the first j with s(j)>K. All preceding terms of g(K) vanish and all subsequent terms form a geometric tail. Its exact sum is 2*D*a(j), strictly below 2*D/(K+1/4). The bound D<=N+1 gives the displayed strict inequality, including the case D=N+1. The proof establishes summability before evaluating the real infinite sum. A physical ordinate cutoff k>0 corresponds to K=k^2, yielding the bound 2*(N+1)/(k^2+1/4).

This is an abstract support construction. It does not assert that the constructed points are zeros of zeta, or that they preserve additional exact head observations. No RH or simplicity assumption about actual zeta zeros enters the theorem.

## References

- Truth anchor: `D5/S3/Zeros/Repulsion/GeometricSpectralCompletion.exists_completion`
