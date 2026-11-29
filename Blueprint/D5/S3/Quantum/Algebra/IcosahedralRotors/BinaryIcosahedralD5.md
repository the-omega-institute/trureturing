# The binary icosahedral group over the golden integers

## Abstract

The golden half-icosians, their five Hurwitz conjugates, and commutator generation.

Use GoldenInt from D5.S0.Carrier.Ring for the quaternion coefficients. Its distinguished generator maps to Mathlib's real golden ratio. Write b for the doubled coordinates in the ordered Hamilton basis and q for the multiplicative real realization. The first eight doubled coordinates are the permutations of (plus or minus 2, 0, 0, 0). The next sixteen are all independent sign choices of (1, 1, 1, 1). The last ninety-six are the even coordinate permutations of (0, 1, phi minus 1, phi), with all independent sign choices for the three nonzero entries.

**Theorem 1.1 (Golden coordinates and unit quaternions).**

$$Injective(q) \land (\forall (g: 2I), NormSq(b(g)) = 4 \land NormSq(q(g)) = 1 \land b(g^{-1}) = b(g)^{*} \land (\forall (h: 2I), b(g \cdot h) + b(g \cdot h) = b(g) \cdot b(h)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/IcosahedralRotors/BinaryIcosahedralD5.golden_quaternion_embedding` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The scalar embedding sends a plus b times the golden generator to a plus b times the real golden ratio. The irrationality of the golden ratio makes it injective. The sum of the squared doubled coordinates is four in each family. For the last family, the squares of the two golden entries sum to three. Multiplication by either generator satisfies the doubled Hamilton product on each of the 120 coordinates. Each element has a word in the two generators, so the same product identity holds for arbitrary elements. Inversion changes the signs of the three imaginary coordinates.

**Theorem 1.2 (Conjugation on the five Hurwitz configurations).**

$$Card(2I) = 120 \land Injective(H) \land (\forall (g: 2I), \forall (k: Fin 5), C(g, H(k)) = H(\pi(g)(k))) \land Surjective(\pi) \land \ker(\pi) = \{1, -1\} \land Card(\ker(\pi)) = 2$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/IcosahedralRotors/BinaryIcosahedralD5.icosahedral_double_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let H(k) be the conjugate of the twenty-four Hurwitz units by the kth power of s, for the five indices from zero through four. Write C(g, H(k)) for pointwise quaternion conjugation. The action of s is the five-cycle in index order, and the action of t is the three-cycle sending 1 to 4, 4 to 2, and 2 to 1. Conjugation respects products, and the five sets are distinct. Thus the permutation of the five sets defines a homomorphism into the alternating group on the five indices. Its kernel contains just the two scalar elements, and its image has order sixty, the order of the alternating group.

**Theorem 1.3 (A commutator and one conjugate generate both groups).**

$$s = c \cdot d \land t = c \cdot d \cdot d \land Closure(\{c, d\}) = Top_{2I} \land Closure(\{\pi(c), \pi(d)\}) = Top_{A_{5}} \land Commutator(2I) = Top_{2I} \land Commutator(A_{5}) = Top_{A_{5}} \land \neg IsSolvable(2I) \land \neg IsSolvable(A_{5})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/IcosahedralRotors/BinaryIcosahedralD5.commutator_generation_and_perfection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The doubled coordinates of s are (phi, phi minus 1, 1, 0). Those of t are (1, 1, 1, 1). Put c equal to the commutator of s and t in the order s times t times inverse s times inverse t. Put d equal to its conjugate by the positive j unit. The two displayed products give back s and t. Their images therefore generate the alternating group. Normality puts c and d in the commutator subgroup. The alternating group also satisfies Mathlib's perfection theorem for at least five letters. The derived series of each group stays at the full group.

**Theorem 1.4 (Homomorphisms into abelian groups).**

$$\forall (A: Type), [CommGroup(A)], \forall (f: MonoidHom(2I, A)), \forall (g: 2I), f(g) = 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/IcosahedralRotors/BinaryIcosahedralD5.abelian_hom_trivial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A homomorphism to an abelian group kills the designated commutator c and hence also its conjugate d. Those two elements generate the group.

**Theorem 1.5 (Every map from the binary icosahedral group to a solvable group has nontrivial kernel).**

$$\forall (S: Type), [Group(S)], [IsSolvable(S)], \forall (f: MonoidHom(2I, S)), \neg Injective(f) \land \ker(f) \neq \perp$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/IcosahedralRotors/BinaryIcosahedralD5.binary_icosahedral_hom_to_solvable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An injective homomorphism into a solvable group would make the binary icosahedral group solvable. Triviality of the kernel is equivalent to injectivity.

**Theorem 1.6 (Every map from the alternating group on five letters to a solvable group has nontrivial kernel).**

$$\forall (S: Type), [Group(S)], [IsSolvable(S)], \forall (f: MonoidHom(A_{5}, S)), \neg Injective(f) \land \ker(f) \neq \perp$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/IcosahedralRotors/BinaryIcosahedralD5.alternating_five_hom_to_solvable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An injective homomorphism into a solvable group would make the alternating group on five letters solvable. This also rules out a solvable quotient with trivial kernel.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/IcosahedralRotors/BinaryIcosahedralD5.abelian_hom_trivial`
- Truth anchor: `D5/S3/Quantum/Algebra/IcosahedralRotors/BinaryIcosahedralD5.alternating_five_hom_to_solvable`
- Truth anchor: `D5/S3/Quantum/Algebra/IcosahedralRotors/BinaryIcosahedralD5.binary_icosahedral_hom_to_solvable`
- Truth anchor: `D5/S3/Quantum/Algebra/IcosahedralRotors/BinaryIcosahedralD5.commutator_generation_and_perfection`
- Truth anchor: `D5/S3/Quantum/Algebra/IcosahedralRotors/BinaryIcosahedralD5.golden_quaternion_embedding`
- Truth anchor: `D5/S3/Quantum/Algebra/IcosahedralRotors/BinaryIcosahedralD5.icosahedral_double_cover`
- Dependency: [D5/S0/Carrier/Ring](../../../../S0/Carrier/Ring.md)
