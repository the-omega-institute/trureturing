# Properness characterizes the finite common-error criterion

## Abstract

Properness and the universal finite common-error codimension criterion.

**Theorem 1.1 (Properness is equivalent to the universal codimension criterion).**

$$\forall K: Type, [NormedField\left(K\right)], FiniteErrorCriterion\left(K\right) \Leftrightarrow ProperSpace\left(K\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/VectorSpaces/ProperFieldErrorCodimensionClassification.finite_error_criterion_iff_proper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every normed field K:Type u with its existing norm, let FiniteErrorCriterion(K) quantify over every natural N, every normed K-vector space F:Type(max u v), every K-linear subspace M of F, independent families X_n:Type(max u w) and Y_n:Type(max u z), where X_n is normed and Y_n is algebraic, and all K-linear maps T_n:X_n→Y_n, I_n:F→Y_n and G_n:(Fin N→K)→Y_n. The independent universe parameters v,w,z are arbitrary. G_n is fixed before f.

The first premise is: for every f:F there exist u_f(n):X_n, c_f(n):Fin N→K and B_f:Real with 0≤B_f such that for every n, ‖u_f(n)‖≤B_f and T_n(u_f(n))=I_n(f)+G_n(c_f(n)). The second premise is: for every StrictMono φ:Nat→Nat, every f_j:F tending in norm to f_0:F, every x_j:X_(φ(j)) and every B:Real, if 0≤B, ‖x_j‖≤B and T_(φ(j))(x_j)=I_(φ(j))(f_j) for every j, then f_0 belongs to M. Under these two premises, the criterion concludes both actual FiniteDimensional K (F/M) and finrank_K(F/M)≤N.

The theorem states that this complete universal criterion holds exactly when K has ProperSpace. No scalar completeness, nontrivial norm, infinitude, Archimedean property, real scalar action, completeness of F or X_n, topology on Y_n, continuity of maps, coefficient bound, uniform bound in f, or closedness of M is assumed. N=0, zero spaces, arbitrary varying targets, and every StrictMono remain included.

For the converse, failure of properness supplies a bounded sequence in a closed ball with no convergent strictly monotone subsequence. The graph maps x ↦ (x,s_n x), with one fixed error coordinate, satisfy the first premise. Coordinate limits force every exact varying-target limit to be zero: a nonzero first coordinate would make the bad slopes converge by division, while a zero first coordinate makes the second product tend to zero by boundedness. The resulting two-dimensional quotient contradicts the N=1 bound.

For the proper direction, independently sized X_n and Y_n are lifted to a common universe, transported through the linear equivalences, and supplied to the finite common-error codimension theorem. The quotient conclusion is then transported back to the original carriers.

The conclusion is algebraic finite dimensionality and the sharp finrank bound. It makes no closed-range or PDE assertion.

## References

- Truth anchor: `D5/S3/Topology/VectorSpaces/ProperFieldErrorCodimensionClassification.finite_error_criterion_iff_proper`
- Dependency: [D5/S3/Topology/ProperFieldErrorCodimension](../ProperFieldErrorCodimension.md)
