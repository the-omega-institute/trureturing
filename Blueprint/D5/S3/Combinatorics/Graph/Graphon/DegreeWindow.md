# A type-measurable degree window

## Abstract

The type sample determines the early threshold through a conditional first moment.

Let μ be a probability measure on the type space and W a symmetric measurable unit-interval kernel. Fix a natural r. Write L(x,s) for the expected number of vertices of degree at most r conditional on types x at cut s. The event B consists of L(x,qₙ)≤hₙ, an early low count strictly between zero and n+1−r, every late degree greater than r, and no new edge joining two early low vertices. The probability uses the joint law of n+1 types and the two cuts. Write aₙ for initialCut n. In the eventual condition all three requirements hold for every type vector x.

**Theorem 1.1 (A type-measurable degree window).**

$$\begin{aligned}g(t)=o(t) (t\to0^{+}) \implies \exists q,h,p,\\\forall n, 0 < q_n \le 1, p_n : X^{n+1}\to[0,q_n], Measurable(p_n),\\q_{n+1} \le q_n, q_n\to0, h_n\to\infty, q_n h_n^2\to0,\\a_n \le p_n(x) eventually, L(x,q_n) \le h_n \implies L(x,p_n(x))=h_n,\\h_n < L(x,q_n) \implies p_n(x)=q_n \quad (eventual),\\\lim_{n\to\infty} P_{p_n,q_n}(B_n)=1.\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Graphon/DegreeWindow.exists_joint_degree_window` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The type sample determines the early threshold through a conditional first moment. Both cuts use the same pair statuses. A shared bound controls low vertices and edges between them over the whole window up to the late threshold.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Graphon/DegreeWindow.exists_joint_degree_window`
- Dependency: [D5/S3/Combinatorics/Graph/Graphon/DegreeFirstMoment](DegreeFirstMoment.md)
