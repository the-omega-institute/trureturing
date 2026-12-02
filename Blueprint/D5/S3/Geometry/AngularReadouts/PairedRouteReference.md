# Common and separately fitted references

## Abstract

Two route signals share a reference direction at every labeled address. How many addresses can force their signed overlaps to differ, and what happens if each route can fit its own reference?

**Theorem 1.1 (Common blind directions and compatible observations).**

$$\begin{aligned}&W=\operatorname{span}\{ a_i-b_i\},\\&(\exists h, \Vert h\Vert=1, \forall i, \langle a_i,h\rangle=\langle b_i,h\rangle) \Leftrightarrow W\neq \mathbb{R}^d,\\&n<d \Rightarrow W\neq \mathbb{R}^d,\\&(\exists r, \forall i, \max(\lvert r_i-x_i\rvert,\lvert r_i-y_i\rvert)\leq e_i)\\&\quad \Leftrightarrow \forall i, \lvert x_i-y_i\rvert\leq2e_i,\\&0<B \Rightarrow (M(z)=M(w) \Leftrightarrow z=w \lor z=-w \lor z^2+w^2=12B)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/PairedRouteReference.blind_reference_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In dimension d, take any n labeled pairs of vectors aᵢ,bᵢ and a common unit reference h. Both routes give the same signed overlap at every address exactly when h is orthogonal to W. A proper subspace has a nonzero orthogonal vector, which can be normalized. Fewer than d vectors span a proper subspace. The resulting common reference also gives equal readings after applying any scalar function at each address.

For arbitrary two labeled response vectors x,y, a single reported vector can lie within the coordinatewise error tolerances eᵢ of both exactly under the displayed inequalities. Necessity follows by the triangle inequality, and the componentwise midpoints give a report attaining the bound.

At dimension zero no unit reference exists and the difference span is the whole zero space. The span equivalence specializes directly. The signed-reading clause quantifies over the available unit references.

For positive squared scale B the signed overlap z is in homogeneous coordinates. Dividing by 4√B gives the normalized signed overlap. Its square is X=z²/(16B), and M(z)=8(1+3X−4X²)/15. Then M(z)−M(w) factors as (z−w)(z+w)(12B−z²−w²)/(120B²), which gives the three alternatives in the last equivalence.

Worked example. The two scalar-first homogeneous waist-route quaternions are (745,144,0,0) and (756,65,0,0), both of squared norm 575761. Generate the eight gate numerators (1,±1,±1,±1) in lexicographic sign order with plus first. The right gate index occupies the low three bits of the address. For A=(1,1,1,1), B=(1,1,1,−1) and C=(1,1,−1,1), the addresses 0,1,2,8 select (A,A),(A,B),(A,C),(B,A). At each address take the Hamilton product L q conjugate(R) for both raw routes.

Each resulting vector has squared norm 16·575761. The four left-minus-right rows in the stated order have determinant −4374612992. The general span criterion therefore excludes a common signed blind direction. Any three addresses do admit one. With separately fitted references h₀=(1,0,0,0) and h₁=(180,0,−19,0)/181, both pilots have unit norm, their directions differ up to sign, and the four signed readings on either route are 2980,1778,1202,1202. Any scalar postprocessing agrees on those pairs. The standard-library Python example in the PR verifies every value from the raw inputs. https://github.com/the-omega-institute/trureturing/pull/38196

For the mixed meter take the squared scale 575761. A positive separation margin for the same four addresses with a shared reference needs the nonlinear collision analysis. The book experiment supplies executable rational chart bounds and an upper witness. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7336103764

For separately fitted references and this mixed meter, the linked book certificate reduces all 906192 six-address subsets of the 32 distinct unsigned address pairs to 14848 symmetry orbits, finding a collision for each representative. Its separate seven-address calculation proves sufficiency of 4,11,15,17,24,27,28 in the same convention. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7336469736

## References

- Truth anchor: `D5/S3/Geometry/AngularReadouts/PairedRouteReference.blind_reference_law`
