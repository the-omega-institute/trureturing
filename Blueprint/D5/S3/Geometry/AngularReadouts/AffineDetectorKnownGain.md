# Affine detector with known gain

## Abstract

An affine scalar detector has an unknown bias and a supplied positive gain. We classify its matched readings and determine the minimum size of a fixed table that identifies every rotation.

**Theorem 1.1 (Exact image and rotation fibers for matched readings).**

$$\begin{aligned}&\text{For every} g \in \mathbb{R}_{>0}, A,B \in \mathbb{R}^2, \text{write}\\&w=A-B,\quad m=\frac{A+B}{2}\\&C=g^2-\frac{w_1^2+w_2^2}{4},\quad c=1-\frac{w_1^2+w_2^2}{2g^2}\\&z_0=\frac{m_1w_1+m_2w_2}{w_1+w_2},\quad s_0=\frac{(m_1-z_0)w_2-(m_2-z_0)w_1}{g^2}\\&s=\frac{\sqrt{\frac{C}{2}}(w_2-w_1)}{g^2}\\&\mathcal{R}=\left\{(q_c,q_s) \in \mathbb{R}^2 \mid q_c^2+q_s^2=1\right\},\quad I=(1,0),\quad H=(-1,0)\\&F(q) \Leftrightarrow \exists z,a,b \in \mathbb{R}, a^2+b^2=g^2 \land A=(z+a,z+b) \land\\&\quad B=(z+aq_c+bq_s,z+bq_c-aq_s)\\&w=(0,0) \longrightarrow \left[\begin{aligned}&((\exists q \in \mathcal{R}, F(q)) \Leftrightarrow (A_1-A_2)^2\le2g^2)\\&\land (\forall q \in \mathcal{R}, F(q) \Leftrightarrow (A_1-A_2)^2\le2g^2 \land q=I)\end{aligned}\right]\\&w_1+w_2\neq0 \longrightarrow \left[\begin{aligned}&((\exists q \in \mathcal{R}, F(q)) \Leftrightarrow (m_1-z_0)^2+(m_2-z_0)^2=C)\\&\land (\forall q \in \mathcal{R}, F(q) \Leftrightarrow (m_1-z_0)^2+(m_2-z_0)^2=C \land q_c=c \land q_s=s_0)\end{aligned}\right]\\&w\neq(0,0) \land w_1+w_2=0 \longrightarrow \left[\begin{aligned}&((\exists q \in \mathcal{R}, F(q)) \Leftrightarrow m_1w_1+m_2w_2=0 \land 0\le C)\\&\land (\forall q \in \mathcal{R}, F(q) \Leftrightarrow m_1w_1+m_2w_2=0 \land 0\le C \land q_c=c \land (q_s=s \lor q_s=-s))\\&\land \left(\begin{aligned}&m_1w_1+m_2w_2=0 \land 0\le C \longrightarrow \exists p,r \in \mathcal{R}, F(p) \land F(r) \land\\&\quad p_c=r_c \land p_s=-r_s \land\\&\quad (p=r \Leftrightarrow C=0) \land (p=H \Leftrightarrow C=0)\end{aligned}\right)\end{aligned}\right]\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/AffineDetectorKnownGain.matched_fit_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A and B be the two reading pairs from the coordinate pointers on the reference and transported routes. With j=(1,1), put w=A−B, m=(A+B)/2 and C=g²−‖w‖²/4. For a bias z the centered midpoint is n=m−zj. The two coefficient vectors are d=n+w/2 and v=n−w/2. They both have squared gain g² exactly when n·w=0 and ‖n‖²=C.

The rotation takes v to d. The cosine is d·v/g²=1−‖w‖²/(2g²) and the sine is det(v,d)/g²=det(n,w)/g². This fixes the cosine across a whole rotation fiber.

For coincident pairs the fiber is empty if (A₁−A₂)²>2g² and consists of the identity up to and including equality. When w₁+w₂≠0, orthogonality forces z=z₀. The fiber is empty if this bias fails the squared norm equation and otherwise contains the single rotation with coordinates (c,s₀). In this feasible case C=0 gives the half-turn.

The formulas use Lean’s real division and square root, with division by zero and the square root of a negative real both giving zero. The z₀ and s₀ values are used only when w₁+w₂≠0. For nonzero w with w₁+w₂=0, the fiber is empty unless m·w=0 and C≥0. In the feasible case the centered midpoint is n=tj with t=±√(C/2). At C=0 the fiber consists of the half-turn. For C>0 the two sines are nonzero and opposite, giving exactly two distinct inverse rotations.

**Theorem 1.2 (Four or fewer fixed shots always have an antipodal collision).**

$$\begin{aligned}&\forall g \in \mathbb{R}_{>0},\quad\forall L,M \in \mathrm{List}(\mathrm{UnitPointer}),\\&|L|+|M|\le4\Rightarrow\\&\exists d_+,d_-,q_+,q_-, G(d_+)=G(d_-)=g^2,\\&(q_-)_c=-(q_+)_c \land (q_-)_s=-(q_+)_s \land\\&Y_{L,M}(d_+,q_+)=Y_{L,M}(d_-,q_-)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/AffineDetectorKnownGain.four_shot_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fixed table consists of ordered reference and transported lists L and M of UnitPointer elements, the real pairs (x,y) with x²+y²=1. Here G is the detector’s squared gain and Y is the grouped readout for the indexed table. Grouping a table by its two known routes preserves reading equality, including repeated pointers and empty lists. At every supplied gain g>0, any table of total length at most four has two detector–rotation pairs with identical readings and antipodal rotations. Each detector has squared gain g².

If a route has a common perpendicular, use opposite vectors of length g on that route and keep the other route fixed. Both biases are zero. Negating one coefficient vector negates both rotation coordinates, which are the dot product and the oriented determinant divided by g².

Otherwise each route has two independent pointers. Let the vectors pairing to one with both pointers be a·e and b·f, where e and f are unit vectors and a,b>0. Write J for the positive quarter turn. Set t=g/√(a²+b²). Use bias ∓t, reference vector t(±a·e+b·J e), and transported vector t(±b·f−a·J f). All four vectors have length g. On either route the displacement pairs to ±t with each pointer, canceling the bias. The swapped transverse lengths and opposite orientations make the two dot products negatives of one another, and likewise the two oriented determinants.

Five shots suffice. The design uses the first coordinate pointer, its negative, and the second coordinate pointer on the reference route, then both coordinate pointers on the transported route. The antipodal reference pair fixes the bias. On data from a detector of gain g>0 the calibrated squared gain is g², so the five-shot inverse gives a unique rotation. The antipodal rotations are distinct by the unit-circle equation, so the collision makes five the exact minimum. `D5/S3/Geometry/AngularReadouts/SingleAxisPhaseInversion.five_exposure_inverse`

## References

- Truth anchor: `D5/S3/Geometry/AngularReadouts/AffineDetectorKnownGain.four_shot_collision`
- Truth anchor: `D5/S3/Geometry/AngularReadouts/AffineDetectorKnownGain.matched_fit_iff`
- Truth anchor: `D5/S3/Geometry/AngularReadouts/SingleAxisPhaseInversion.five_exposure_inverse`
- Dependency: [D5/S3/Geometry/AngularReadouts/SingleAxisPhaseInversion](SingleAxisPhaseInversion.md)
