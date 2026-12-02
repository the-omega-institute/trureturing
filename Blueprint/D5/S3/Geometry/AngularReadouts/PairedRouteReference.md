# Common and separately fitted references

## Abstract

Two route signals share a reference direction at every labeled address. How many addresses can force their signed overlaps to differ, and what happens if each route can fit its own reference?

**Theorem 1.1 (Common blind directions and an exact four-address refit).**

$$\begin{aligned}&W=\operatorname{span}\{ a_i-b_i\},\\&(\exists h, \Vert h\Vert=1, \forall i, \langle a_i,h\rangle=\langle b_i,h\rangle) \Leftrightarrow W\neq \mathbb{R}^d,\\&n<d \Rightarrow W\neq \mathbb{R}^d,\\&(\exists r, \forall i, \max(\lvert r_i-x_i\rvert,\lvert r_i-y_i\rvert)\leq e_i)\\&\quad \Leftrightarrow \forall i, \lvert x_i-y_i\rvert\leq2e_i,\\&W_{\mathrm{waist}}=\mathbb{R}^4,\quad h_0=(1,0,0,0),\quad h_1=\frac{(180,0,-19,0)}{181},\\&\forall i\in \{0,1,2,8\},\quad \langle a_i,h_0\rangle=\langle b_i,h_1\rangle,\\&M(z)=M(w) \Leftrightarrow z=w \lor z=-w \lor z^2+w^2=12\cdot575761\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/PairedRouteReference.blind_reference_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In dimension d, take any n labeled pairs of vectors aᵢ,bᵢ and a common unit reference h. Both routes give the same signed overlap at every address exactly when h is orthogonal to W. A proper subspace has a nonzero orthogonal vector, which can be normalized. Fewer than d vectors span a proper subspace. The resulting common reference also gives equal readings after applying any scalar function at each address.

For arbitrary two labeled response vectors x,y, a single reported vector can lie within the coordinatewise error tolerances eᵢ of both exactly under the displayed inequalities. Necessity follows by the triangle inequality, and the componentwise midpoints give a report attaining the bound.

For the waist experiment, the scalar-first homogeneous route quaternions are (745,144,0,0) and (756,65,0,0). Each has squared norm 575761. The address packs the right trigram into the low three bits, with zero denoting plus in scalar-first coordinate order. In address order 0,1,2,8, the left and right unit gate numerators are selected from A=(1,1,1,1), B=(1,1,1,−1) and C=(1,1,−1,1). The four pairs are (A,A),(A,B),(A,C),(B,A). Form each route vector by the Hamilton product L q conjugate(R). Their homogeneous squared norm is 16·575761. The four difference vectors span real four-space: their four homogeneous overlap equations force all reference coordinates to zero. Every three-address choice, including choices from the other native gates, admits a common signed blind reference by the dimension bound.

Separate unit references h₀,h₁ produce the same signed readings at all four labels. Their first coordinates differ even after either sign choice. Every scalar postprocessing therefore agrees in this separately fitted experiment. For the specified mixed meter set X=z²/(16·575761) and M(z)=8(1+3X−4X²)/15. Factoring M(z)−M(w) gives the three displayed possibilities for a collision. For a common reference these extra equalities matter whenever only the mixed-meter values are available.

At dimension zero no unit reference exists and the difference span is the whole zero space. The design-wide equivalence specializes directly, since only the observed readings quantify over an existing unit reference. The linked book comment gives the numerical common-reference separation bound for this nonlinear meter. Its separate rational certificate verifies the four coordinate charts and the upper witness. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7336103764

For these two routes and this mixed meter, a subsequent computational certificate in the book finds that seven fixed labeled native addresses are necessary and sufficient when each route fits its own reference. In the same plus-first address convention, one sufficient set is 4,11,15,17,24,27,28. The certificate covers all six-address choices. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7336469736

## References

- Truth anchor: `D5/S3/Geometry/AngularReadouts/PairedRouteReference.blind_reference_law`
