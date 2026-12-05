# Continuous Cohomology with Two-Point Orbits

## Abstract

A countable group with infinite faithful image can have every continuous real cocycle a continuous coboundary.

**Theorem 1.1 (One continuous transfer from a common flip).**

$$\forall G: \operatorname{Type}, \forall X: \operatorname{Type}, [\operatorname{Group}\left(G\right)] [\operatorname{TopologicalSpace}\left(X\right)] \forall alpha: \operatorname{MonoidHom}\left(G, \operatorname{Homeomorph}\left(X, X\right)\right), (\forall g: G, \operatorname{mul}\left(g, g\right) = 1) \Rightarrow \forall h: G, (\forall g: G, \forall x: X, \operatorname{apply}\left(alpha, g, x\right) = x \lor \operatorname{apply}\left(alpha, g, x\right) = \operatorname{apply}\left(alpha, h, x\right)) \Rightarrow \forall c: \operatorname{Function}\left(G, \operatorname{ContinuousMap}\left(X, \mathbb{R}\right)\right), (c \in \operatorname{Z1}\left(alpha\right)) \Rightarrow \forall g: G, \forall x: X, \operatorname{apply}\left(c, g, x\right) = \operatorname{apply}\left(\operatorname{delta}\left(alpha, \operatorname{smul}\left(-\frac{1}{2}, \operatorname{apply}\left(c, h\right)\right)\right), g, x\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/OrbitClosure/CountableCocycleRefutation.two_point_transfer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Boris Petković (2026). *Classification of some cohomologically C0-stable continuous group actions on metric spaces*. URL: <https://arxiv.org/abs/2607.11171v1>.

*Commentary.*

G and X range over independent universes. G is a group and X is any topological space. The homomorphism alpha takes values in actual homeomorphisms of X. Every element has square equal to the identity. The element h is fixed before the cocycle is chosen, and every g sends each x either to x or to alpha(h)(x). Z1(alpha) contains every family c:G to C(X,R) satisfying c(gh)(x)=c(g)(alpha(h)(x))+c(h)(x), for all g,h,x. There is no boundedness condition on the group coordinate.

For a continuous u, delta(alpha,u)(g)(x)=u(alpha(g)(x))-u(x). The theorem uses the same function u=-(1/2)c(h) for every g and x. It is continuous because c(h) is continuous. The identity equation first gives c(1)(x)=0. If g fixes x, applying the cocycle identity to g squared forces c(g)(x)=0. Otherwise alpha(g)(x)=alpha(h)(x), and hg fixes x. Since hg also has square one, its cocycle value vanishes. Combining this equation with c(h)(alpha(h)(x))=-c(h)(x) gives c(g)(x)=c(h)(x), as required.

Compactness, metrizability, faithfulness and finite generation are not assumptions of this transfer theorem. The generic theorem also permits empty X, where its pointwise conclusion is vacuous. The transfer is specified by a formula, with no uniqueness assertion for all transfers. Invariant continuous functions may be added.

**Theorem 1.2 (An actual faithful action with closed full coboundary space).**

$$\left(\left(\left(\left(\left(\left(\left(\left(\left(\left(\left(\left((\operatorname{Countable}\left(ActingGroup\right)) \land (\operatorname{Infinite}\left(ActingGroup\right))\right) \land (\neg{\operatorname{GroupFG}\left(ActingGroup\right)})\right) \land (\operatorname{Nonempty}\left(PhaseSpace\right))\right) \land (\operatorname{CompactSpace}\left(PhaseSpace\right))\right) \land (\operatorname{MetrizableSpace}\left(PhaseSpace\right))\right) \land (\operatorname{Injective}\left(action\right))\right) \land (\operatorname{Infinite}\left(\operatorname{range}\left(action\right)\right))\right) \land (\forall g: ActingGroup, \operatorname{mul}\left(g, g\right) = 1)\right) \land (\forall g: ActingGroup, \forall x: PhaseSpace, \operatorname{apply}\left(action, g, x\right) = x \lor \operatorname{apply}\left(action, g, x\right) = \operatorname{apply}\left(action, flipElement, x\right))\right) \land (\forall x: PhaseSpace, \neg{\operatorname{apply}\left(action, flipElement, x\right) = x})\right) \land (\forall c: \operatorname{Function}\left(ActingGroup, \operatorname{ContinuousMap}\left(PhaseSpace, \mathbb{R}\right)\right), (c \in \operatorname{Z1}\left(action\right)) \Rightarrow \exists u: \operatorname{ContinuousMap}\left(PhaseSpace, \mathbb{R}\right), (\forall g: ActingGroup, \forall x: PhaseSpace, \operatorname{apply}\left(c, g, x\right) = \operatorname{apply}\left(u, \operatorname{apply}\left(action, g, x\right)\right)-\operatorname{apply}\left(u, x\right)) \land (\operatorname{norm}\left(u\right) = \frac{1}{2}\cdot\operatorname{norm}\left(\operatorname{apply}\left(c, flipElement\right)\right)))\right) \land (\operatorname{B}\left(action\right) = \operatorname{Z1}\left(action\right))\right) \land (\operatorname{C0Stable}\left(action\right))$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/OrbitClosure/CountableCocycleRefutation.faithful_infinite_image_vanishing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Boris Petković (2026). *Classification of some cohomologically C0-stable continuous group actions on metric spaces*. URL: <https://arxiv.org/abs/2607.11171v1>.

*Commentary.*

Let F2 be ZMod 2 with its discrete topology. ActingGroup is the multiplicative form of (N to finitely supported F2) times F2. PhaseSpace is (N to F2) times F2, with its product topology. It is nonempty, compact and metrizable. For g=(v,e), the actual action is alpha(g)(y,b)=(y,b+e+sum_n v(n)y(n)); the sum is over the finite support of v. The displayed action homomorphism lands in Homeomorph(PhaseSpace,PhaseSpace). Each shear is its own inverse, and each coordinate evaluation and finite sum is continuous.

In the Lean definitions, pairing(v,y) is the finite sum sum_n v(n)y(n). For each fixed y, character(g,y)=e+pairing(v,y) is additive in the group element g=(v,e). The map shear(g) keeps y fixed and adds this character to b. Its continuity and involutivity define shearHomeomorph(g), with shear(g) as both forward and inverse map. The character multiplication identity then gives action:G to Homeomorph(X,X) as an actual homomorphism. Thus the pairing, character and shear describe the same homeomorphism action used by Z1, delta and B.

The elements supported at one coordinate give an injection of N into ActingGroup. Countability follows from countability of finitely supported functions. This abelian exponent-two group is not finitely generated: Mathlib's CommGroup.finite_of_fg_isMulTorsion would otherwise make it finite. Evaluating a shear at y=0 recovers e. Evaluating it at each coordinate unit vector then recovers every v(n). Thus the action is faithful and its image is infinite.

The element flipElement=(0,1) sends (y,b) to (y,b+1). Every actual orbit consists of those two points, because a value in F2 is either 0 or 1. The common-transfer theorem therefore applies to every continuous real cocycle on this same action. It supplies u=-(1/2)c(flipElement), with exact supremum norm norm(u)=(1/2)norm(c(flipElement)). Mathlib's norm_smul gives this equality because the absolute value of -1/2 is 1/2; it also implies the corresponding upper bound for this same transfer. There is no assertion that the image is finite: there are infinitely many independent shears acting on the two-point fibers.

B(alpha) is the image of the actual operator delta from C(PhaseSpace,R) into ActingGroup to C(PhaseSpace,R). Z1(alpha) is the subset cut out by the right-ordered cocycle equation. Both use that same ambient product of the usual supremum-norm Banach spaces. The theorem proves equality B(alpha)=Z1(alpha) as subsets of this ambient space. C0Stable(alpha) is closedness of B(alpha) inside Z1(alpha) with its induced product topology. The equality makes this subset the whole cocycle space, so it is closed. Uniform convergence in x is retained separately at every group coordinate.

**Theorem 1.3 (Negation of the non-finitely-generated finite-image criterion).**

$$\neg{\forall G: \operatorname{Type}, [\operatorname{Group}\left(G\right)] [\operatorname{Countable}\left(G\right)] (\neg{\operatorname{GroupFG}\left(G\right)}) \Rightarrow \forall X: \operatorname{Type}, [\operatorname{TopologicalSpace}\left(X\right)] [\operatorname{CompactSpace}\left(X\right)] [\operatorname{MetrizableSpace}\left(X\right)] [\operatorname{Nonempty}\left(X\right)] \forall alpha: \operatorname{MonoidHom}\left(G, \operatorname{Homeomorph}\left(X, X\right)\right), \operatorname{C0Stable}\left(alpha\right) \iff \operatorname{Finite}\left(\operatorname{range}\left(alpha\right)\right)}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/OrbitClosure/CountableCocycleRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/petkovic-2026-countable-non-finitely-generated-c0-stability` (refuted) by `D5/S1/Dynamics/OrbitClosure/CountableCocycleRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"petkovic-2026-countable-non-finitely-generated-c0-stability","declaration_gid":"D5/S1/Dynamics/OrbitClosure/CountableCocycleRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Boris Petković (2026). *Classification of some cohomologically C0-stable continuous group actions on metric spaces*. URL: <https://arxiv.org/abs/2607.11171v1>.

*Commentary.*

The definition claim has type Prop and is exactly the displayed universal criterion before negation: for every countable non-finitely-generated group and every nonempty compact metrizable space, closedness of continuous coboundaries in continuous cocycles is equivalent to finite image of the actual homeomorphism action. Here the quantified G and X have Lean type Type 0. The generic two_point_transfer theorem instead has independent universe parameters. The theorem result has type Not claim. The preceding faithful action has closed coboundary space and infinite image, contradicting the necessary direction.

The source Introduction fixes a compact metric space and the uniform norm on real continuous functions. Definition 2.1 specifies the right-ordered cocycle identity and this same coboundary operator; Definition 2.3 defines stability as closedness in the cocycle space. Section 7, item (1), of Petkovic's arXiv:2607.11171v1 asks about countable non-finitely-generated groups and explicitly uses uniform convergence on each group element. This is the product over g of the uniform-norm function spaces, rather than pointwise convergence in x. The compiled claim explicitly requires nonempty X. For empty X, Homeomorph(X,X) has one element and both cocycle and coboundary spaces have one element, so that convention supplies no counterexample. The nonempty witness refutes the source criterion and also its unrestricted all-countable-group extension.

The question is Section 7, item (1), of Petkovic's arXiv:2607.11171v1. Its finitely-generated Theorem A and smooth circle conjecture have separate hypotheses and are unaffected. This construction says nothing specific about the group Q. The mathematical construction and derivation here are attributed to this repository; the source supplies the question and definitions. A finite literature search does not establish originality or publication priority.

## References

- Truth anchor: `D5/S1/Dynamics/OrbitClosure/CountableCocycleRefutation.faithful_infinite_image_vanishing`
- Truth anchor: `D5/S1/Dynamics/OrbitClosure/CountableCocycleRefutation.result`
- Truth anchor: `D5/S1/Dynamics/OrbitClosure/CountableCocycleRefutation.two_point_transfer`
