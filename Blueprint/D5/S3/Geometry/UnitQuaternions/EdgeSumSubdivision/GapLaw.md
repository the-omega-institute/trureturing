# The gap law for edge-sum subdivision

## Abstract

If every edge of squared length greater than two is a cone edge, then the norm product minus the inner product of two vertices of an iterated edge-sum child is at most one, with equality exactly for equal norms and squared distance two.

A labelled tuple of vectors is divided into one central child and one corner child for each label. For three vectors on a plane that misses the origin, the rays of the children meet the plane in the vertices and the edge midpoints of a triangle, so the first step gives the four triangles of its edgewise subdivision, see H. Edelsbrunner and D. R. Grayson, Edgewise subdivision of a simplex, Discrete and Computational Geometry 24 (2000), 707–719, https://doi.org/10.1007/s004540010063. The vertices of a corner child no longer lie on a common plane parallel to the first one, so the later steps divide the edges at other points. The vectors can become arbitrarily long. The theorems below bound the difference between the product of the norms and the inner product of two vertices of a face, uniformly over all iterates. The examples that show why a hypothesis is needed are computed by hand and are not part of the formal proofs.

For two labels and the standard basis of the plane, the vertices of the faces are the neighbours in the Stern–Brocot tree, and the bound is contained in the classical identity (a²+b²)(c²+d²) = (ac+bd)² + (ad−bc)² with ad − bc = ±1.

**Definition 1.1 (Children of a labelled tuple).**

$$\begin{aligned}\forall I, M: \operatorname{Type}, [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)] [\operatorname{AddCommGroup}\left(M\right)] \forall v: I \to M, \forall i, j: I, \\\operatorname{child}\left(v, \operatorname{none}, i\right) = (\sum_{k\in I} v\left(k\right)) - v\left(i\right) \land \left(\operatorname{child}\left(v, \operatorname{some}\left(j\right), j\right) = v\left(j\right) \land \left(i \ne j \Rightarrow \operatorname{child}\left(v, \operatorname{some}\left(j\right), i\right) = v\left(i\right) + v\left(j\right)\right)\right)\end{aligned}$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.child` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Let S be the sum of the tuple. The central child has the vectors S − v(i). The corner child with the letter j keeps the vector v(j) and adds it to every other vector of the tuple. For a triple (a,b,c) the central child consists of b+c, c+a and a+b, and the corner child with the letter of a is (a, a+b, a+c). A tuple with n labels has n+1 children.

**Definition 1.2 (Iterated children).**

$$\begin{aligned}\forall I, M: \operatorname{Type}, [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)] [\operatorname{AddCommGroup}\left(M\right)] \forall v: I \to M, \forall a: \operatorname{Option}\left(I\right), \forall w: \operatorname{List}\left(\operatorname{Option}\left(I\right)\right), \\\operatorname{face}\left(v, []\right) = v \land \operatorname{face}\left(v, a::w\right) = \operatorname{face}\left(\operatorname{child}\left(v, a\right), w\right)\end{aligned}$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.face` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An address is a finite word whose letters are none, for the central child, and some j, for the corner child with the label j. The letters are applied from left to right. The labels of the tuple are carried along, so the vertex with label i of the face at the address w is face(v,w,i).

**Definition 1.3 (The cone of a difference vector).**

$$\begin{aligned}\forall E: \operatorname{Type}, [\operatorname{NormedAddCommGroup}\left(E\right)] [\operatorname{InnerProductSpace}\left(\mathbb{R}, E\right)] \forall d, y: E, \\y \in \operatorname{forwardCone}\left(d\right) \Leftrightarrow \sqrt{\operatorname{max}\left(0, \left\lVert d \right\rVert^{2} - 2\right)} \cdot \left\lVert y \right\rVert \le \langle d, y\rangle\end{aligned}$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.forwardCone` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The cone of d consists of the vectors y whose inner product with d is at least the square root of max(0,|d|²−2) times |y|. For |d|² at most two it is the half-space of vectors with nonnegative inner product with d. By the triangle inequality the cone is closed under addition.

**Definition 1.4 (Cone edges).**

$$\begin{aligned}\forall I, E: \operatorname{Type}, [\operatorname{NormedAddCommGroup}\left(E\right)] [\operatorname{InnerProductSpace}\left(\mathbb{R}, E\right)] \forall v: I \to E, \forall i, j: I, \\\operatorname{ConeEdge}\left(v, i, j\right) \Leftrightarrow \left(\left(\forall k \in I,\; v\left(k\right) \in \operatorname{forwardCone}\left(v\left(i\right) - v\left(j\right)\right)\right) \lor \left(\forall k \in I,\; v\left(k\right) \in \operatorname{forwardCone}\left(v\left(j\right) - v\left(i\right)\right)\right)\right)\end{aligned}$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.ConeEdge` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The edge between the labels i and j is a cone edge if the whole tuple lies in the cone of v(i) − v(j) or in the cone of v(j) − v(i).

**Definition 1.5 (Mirror edges).**

$$\begin{aligned}\forall I, E: \operatorname{Type}, [\operatorname{NormedAddCommGroup}\left(E\right)] [\operatorname{InnerProductSpace}\left(\mathbb{R}, E\right)] \forall v: I \to E, \forall i, j: I, \\\operatorname{MirrorEdge}\left(v, i, j\right) \Leftrightarrow \left(\left\lVert v\left(i\right) - v\left(j\right) \right\rVert^{2} = 2 \land \left(\left\lVert v\left(i\right) \right\rVert = \left\lVert v\left(j\right) \right\rVert \land \left(\forall k \in I,\; k \ne i \Rightarrow \left(k \ne j \Rightarrow \langle v\left(i\right) - v\left(j\right), v\left(k\right)\rangle = 0\right)\right)\right)\right)\end{aligned}$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.MirrorEdge` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The edge between i and j is a mirror edge if the orthogonal reflection in the difference d = v(i) − v(j) exchanges the two vectors and fixes the rest of the tuple, and if |d|² = 2.

**Definition 1.6 (Tame tuples).**

$$\begin{aligned}\forall I, E: \operatorname{Type}, [\operatorname{NormedAddCommGroup}\left(E\right)] [\operatorname{InnerProductSpace}\left(\mathbb{R}, E\right)] \forall v: I \to E, \\\operatorname{Tame}\left(v\right) \Leftrightarrow \left(\left(\forall i \in I,\; \forall j \in I,\; 0 \le \langle v\left(i\right), v\left(j\right)\rangle\right) \land \left(\forall i \in I,\; \forall j \in I,\; i \ne j \Rightarrow \left(\operatorname{MirrorEdge}\left(v, i, j\right) \lor \operatorname{ConeEdge}\left(v, i, j\right)\right)\right)\right)\end{aligned}$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.Tame` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A tuple is tame if all its inner products are nonnegative and each of its edges is a mirror edge or a cone edge.

**Definition 1.7 (Weakly tame tuples).**

$$\begin{aligned}\forall I, E: \operatorname{Type}, [\operatorname{NormedAddCommGroup}\left(E\right)] [\operatorname{InnerProductSpace}\left(\mathbb{R}, E\right)] \forall v: I \to E, \\\operatorname{WeaklyTame}\left(v\right) \Leftrightarrow \left(\forall i \in I,\; \forall j \in I,\; 2 < \left\lVert v\left(i\right) - v\left(j\right) \right\rVert^{2} \Rightarrow \operatorname{ConeEdge}\left(v, i, j\right)\right)\end{aligned}$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.WeaklyTame` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here only the edges of squared length greater than two are restricted, and they have to be cone edges. The signs of the inner products are not restricted. A mirror edge has squared length two, so every tame tuple is weakly tame.

**Theorem 1.8 (The gap law).**

$$\begin{aligned}\forall I, E: \operatorname{Type}, [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)] [\operatorname{NormedAddCommGroup}\left(E\right)] [\operatorname{InnerProductSpace}\left(\mathbb{R}, E\right)] \forall v: I \to E, \\\operatorname{WeaklyTame}\left(v\right) \implies\\\forall w: \operatorname{List}\left(\operatorname{Option}\left(I\right)\right), \forall i, j: I, \\\operatorname{let} p:= \operatorname{face}\left(v, w, i\right), \operatorname{let} q:= \operatorname{face}\left(v, w, j\right);\\\left\lVert p \right\rVert \cdot \left\lVert q \right\rVert - \langle p, q\rangle \le 1 \land\\(\left\lVert p \right\rVert \cdot \left\lVert q \right\rVert - \langle p, q\rangle = 1 \Leftrightarrow \left(\left\lVert p \right\rVert = \left\lVert q \right\rVert \land \left\lVert p - q \right\rVert^{2} = 2\right)) \land\\(\operatorname{LinearIndependent}\left(\mathbb{R}, v\right) \Rightarrow \left(i \ne j \Rightarrow 0 < \left\lVert p \right\rVert \cdot \left\lVert q \right\rVert - \langle p, q\rangle\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.weaklyTame_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here p and q are the vectors with the labels i and j in the face at the address w. The gap |p||q| − ⟨p,q⟩ is at most one on every edge of every face, and it equals one exactly for equal norms and squared edge length two. It is never negative by the Cauchy–Schwarz inequality, and it is positive if the root is linearly independent and the labels are different.

The condition on the long edges cannot be dropped. The orthogonal vectors 2e₁ and 2e₂ have the gap 4. Their difference has the squared length 8 and the inner product 4 with 2e₁, which is less than 2√6, so their edge is not a cone edge. Linear independence is needed for the positive lower bound. If |a| = 1, the tuple (a, 2a) has only one edge, of squared length one, so it is weakly tame, and its gap is zero.

The proof shows that every child of a weakly tame tuple is weakly tame. The central child and the corner children with a letter other than i and j change the difference v(i) − v(j) at most by a sign. The cone of this difference is closed under addition, and every vector of a child is a sum of vectors of the parent, so the cone condition is inherited. The corner child with the letter j has the difference v(i) at the edge between i and j. If |v(i)|² > 2, it therefore has to be shown that every vector v(k) of the tuple lies in the cone of v(i).

First, ⟨v(i),v(k)⟩ is nonnegative. For |v(i) − v(k)|² ≤ 2 this follows from 2⟨v(i),v(k)⟩ = |v(i)|² + |v(k)|² − |v(i) − v(k)|². Otherwise the edge between i and k is a cone edge, and the cone condition for v(k) or for v(i) shows that ⟨v(i),v(k)⟩ is at least |v(k)|² or at least |v(i)|². What remains is an inequality for the Gram determinant of v(i) and v(k). This determinant does not change if v(i) is replaced by v(i) − v(k), and the inequality follows from the cone condition for this difference.

The identity 2(|p||q| − ⟨p,q⟩) = |p−q|² − (|p|−|q|)² gives the bound and the case of equality for |p−q|² ≤ 2. For a longer edge, one of the two vectors, say q, lies in the cone of p − q. With r = √(|p−q|²−2) this means ⟨p,q⟩ ≥ (|q| + r)|q|. If the gap were at least one, then |p||q| would be greater than (|q| + r)|q|, so that |p| > |q| + r, and the same identity would give a gap smaller than one.

**Theorem 1.9 (The square law for integral tuples).**

$$\begin{aligned}\forall I, E: \operatorname{Type}, [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)] [\operatorname{NormedAddCommGroup}\left(E\right)] [\operatorname{InnerProductSpace}\left(\mathbb{R}, E\right)] \forall v: I \to E, \\\operatorname{LinearIndependent}\left(\mathbb{R}, v\right) \implies \operatorname{WeaklyTame}\left(v\right) \implies\\(\forall i \in I,\; \forall j \in I,\; \exists z \in \mathbb{Z},\; \langle v\left(i\right), v\left(j\right)\rangle = z) \implies\\\forall w: \operatorname{List}\left(\operatorname{Option}\left(I\right)\right), \forall i, j: I, i \ne j \implies\\\operatorname{let} p:= \operatorname{face}\left(v, w, i\right), \operatorname{let} q:= \operatorname{face}\left(v, w, j\right);\\((\exists z \in \mathbb{Z},\; \left\lVert p \right\rVert^{2} \cdot \left\lVert q \right\rVert^{2} = z^{2}) \Leftrightarrow \left\lVert p \right\rVert = \left\lVert q \right\rVert) \land\\(\left\lVert p \right\rVert = \left\lVert q \right\rVert \Rightarrow \left(\left\lVert p - q \right\rVert^{2} = 2 \land \left\lVert p \right\rVert^{2} \cdot \left\lVert q \right\rVert^{2} = \left(\langle p, q\rangle + 1\right)^{2}\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.weaklyTame_square_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the inner products of the root tuple are integers, then so are those of every face. Let the product |p|²|q|² be the square of an integer z. Then |p||q| = |z|, and the gap |z| − ⟨p,q⟩ is an integer in the interval (0,1], so it equals one. The gap law gives equal norms and squared edge length two. Conversely, for equal norms the product is the square of the integer |p|², so the gap equals one again and |p||q| = ⟨p,q⟩ + 1.

Each hypothesis is needed. The tuple (a, 2a) with |a| = 1 is weakly tame with integral inner products, but it is linearly dependent, and the product of the squared norms is 4 although the norms are different. The orthogonal vectors e₁ and 2e₂ have the same product and different norms. They are linearly independent with integral inner products, but their edge has the squared length 5 and is not a cone edge. Two vectors with the squared norms 2 and 1/2 at an angle of 60 degrees are linearly independent. Their squared distance is 3/2, so they are weakly tame, and the product of the squared norms is 1. Here the inner product 1/2 is not an integer.

**Theorem 1.10 (The gap law for tame tuples).**

$$\begin{aligned}\forall I, E: \operatorname{Type}, [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)] [\operatorname{NormedAddCommGroup}\left(E\right)] [\operatorname{InnerProductSpace}\left(\mathbb{R}, E\right)] \forall v: I \to E, \\\operatorname{LinearIndependent}\left(\mathbb{R}, v\right) \implies \operatorname{Tame}\left(v\right) \implies\\\forall w: \operatorname{List}\left(\operatorname{Option}\left(I\right)\right), \forall i, j: I, i \ne j \implies\\\operatorname{let} p:= \operatorname{face}\left(v, w, i\right), \operatorname{let} q:= \operatorname{face}\left(v, w, j\right);\\(\left\lVert v\left(i\right) \right\rVert = \left\lVert v\left(j\right) \right\rVert \land \left(\left(\neg \operatorname{some}\left(i\right) \in w\right) \land \left(\neg \operatorname{some}\left(j\right) \in w\right)\right) \implies\\\left\lVert p \right\rVert = \left\lVert q \right\rVert \land p - q = (-1)^{\operatorname{count}\left(\operatorname{none}, w\right)} \cdot (v\left(i\right) - v\left(j\right)) \land \left\lVert p \right\rVert \cdot \left\lVert q \right\rVert - \langle p, q\rangle = 1) \land\\(\neg \left(\left\lVert v\left(i\right) \right\rVert = \left\lVert v\left(j\right) \right\rVert \land \left(\left(\neg \operatorname{some}\left(i\right) \in w\right) \land \left(\neg \operatorname{some}\left(j\right) \in w\right)\right)\right) \implies\\\left\lVert p \right\rVert \ne \left\lVert q \right\rVert \land 0 < \left\lVert p \right\rVert \cdot \left\lVert q \right\rVert - \langle p, q\rangle \land \left\lVert p \right\rVert \cdot \left\lVert q \right\rVert - \langle p, q\rangle < 1)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.tame_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a tame root the address decides which edges have gap one. An edge of the root with equal norms is a mirror edge, because a cone edge has different norms. It stays a mirror edge in every child whose letter is not one of its two labels. A central letter reverses the difference of the two vectors, and a corner letter does not change it, so the sign of the difference is determined by the parity of the number count(none,w) of central letters in the address. A corner letter that belongs to the edge turns it into a cone edge, and a cone edge stays a cone edge in all further children. Cone edges have different norms and a gap smaller than one.

The sign condition in the definition of a tame tuple is needed here. The vectors (1/√2, 1/√6) and (−1/√2, 1/√6) form a mirror edge, and their inner product is −1/3. The corner child with the letter of the first vector consists of this vector and the sum (0, 2/√6). Both have the squared norm 2/3, although a label of the edge occurs in the address.

The condition on the short edges cannot be dropped either. All edges of the triple e₁, e₂ and c = (3/5, 3/10, 1/10) have squared length at most two, and e₁ and e₂ have equal norms. The corner child with the letter of c contains e₁ + c and e₂ + c, whose norms are different. Linear independence is needed because the tuple (a, 2a) with |a| = 1 is tame and has gap zero.

**Theorem 1.11 (A family of tame roots).**

$$\begin{aligned}\forall I, E: \operatorname{Type}, [\operatorname{DecidableEq}\left(I\right)] [\operatorname{NormedAddCommGroup}\left(E\right)] [\operatorname{InnerProductSpace}\left(\mathbb{R}, E\right)] \forall v: I \to E, \forall t: \mathbb{R}, \\0 \le t \implies\\(\forall i \in I,\; \forall j \in I,\; \langle v\left(i\right), v\left(j\right)\rangle = (\operatorname{if} i = j \operatorname{then} 1 \operatorname{else} 0) + t) \implies\\\operatorname{LinearIndependent}\left(\mathbb{R}, v\right) \land \operatorname{Tame}\left(v\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.formRoot_tame` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finitely many labels, the numbers on the right are the Gram matrix of the standard basis for the quadratic form ∑ x(i)² + t(∑ x(i))². All vectors have the squared norm 1 + t, their differences have the squared length two, and v(i) − v(j) is orthogonal to every other vector of the tuple. So every edge is a mirror edge. Linear independence follows by pairing a finite linear relation with each of its vectors and adding the results.

The condition t ≥ 0 is needed as soon as there are two labels. The inner product of two different vectors is t, and in a tame tuple it is not negative.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.ConeEdge`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.MirrorEdge`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.Tame`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.WeaklyTame`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.child`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.face`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.formRoot_tame`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.forwardCone`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.tame_gap`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.weaklyTame_gap`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw.weaklyTame_square_law`
