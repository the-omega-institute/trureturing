# The native cubic coinvariant pairing

## Abstract

Integral cubic isometries determine ternary Heisenberg commutator pairings.

Let L be a torsion-free integer module, B a symmetric integral bilinear form, and g an invertible integral linear isometry satisfying x+g(x)+g(g(x))=0 for every x. Assume perfectness modulo three in the exact integral sense: if every B(x,y) is divisible by three, then x=3z for some z in L. Set D=1-g, Dstar=1-g² and Q=L/range(D); pi is the quotient projection. Set c(x,y)=B(Dx,y) modulo three. The native map beta on Q×Q takes values in ZMod 3 and is integer bilinear.

**Theorem 1.1 (Integral duality supplies perfectness modulo three).**

$$\operatorname{Bijective}\left(B\right) \Rightarrow \forall (x : L), (\forall (y : L), \operatorname{divides}\left(3, \operatorname{B}\left(x, y\right)\right)) \Rightarrow \exists (z : L), x = \operatorname{smul}\left(3, z\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/CubicHeisenbergPairing.perfect_mod_three_of_unimodular` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here bijectivity means that x maps bijectively to the integral linear functional y↦B(x,y) in Hom(L,Z). When all these values are multiples of three, their quotients by three form an integral linear functional. Integral duality represents it by z, and injectivity gives x=3z. This uses no chosen basis and no cubic isometry.

**Theorem 1.2 (Descent, exact radical and nondegeneracy).**

$$(\forall (x : L), (\operatorname{Dstar}\left(\operatorname{D}\left(x\right)\right) = \operatorname{smul}\left(3, x\right)) \land (\operatorname{D}\left(\operatorname{Dstar}\left(x\right)\right) = \operatorname{smul}\left(3, x\right)) \land (\operatorname{D}\left(\operatorname{D}\left(x\right)\right) = \operatorname{smul}\left(-3, \operatorname{g}\left(x\right)\right))) \land (\forall (x : L), \forall (y : L), \operatorname{c}\left(x, y\right) = \operatorname{mod3}\left(\operatorname{B}\left(\operatorname{g}\left(x\right), y\right) + \operatorname{mul}\left(2, \operatorname{B}\left(\operatorname{g}\left(\operatorname{g}\left(x\right)\right), y\right)\right)\right)) \land (\forall (x : L), \forall (y : L), \operatorname{c}\left(x, y\right) + \operatorname{c}\left(y, x\right) = 0) \land (\forall (x : L), \operatorname{c}\left(x, x\right) = 0) \land (\forall (x : L), (\forall (y : L), \operatorname{c}\left(x, y\right) = 0) \Leftrightarrow x \in \operatorname{range}\left(D\right)) \land (\forall (x : L), \forall (y : L), \forall (a : L), \forall (b : L), \operatorname{c}\left(x + \operatorname{D}\left(a\right), y + \operatorname{D}\left(b\right)\right) = \operatorname{c}\left(x, y\right)) \land (\forall (q : Q), \operatorname{smul}\left(3, q\right) = 0) \land (\forall (x : L), \forall (y : L), \operatorname{beta}\left(\operatorname{pi}\left(x\right), \operatorname{pi}\left(y\right)\right) = \operatorname{c}\left(x, y\right)) \land (\forall (q : Q), \operatorname{beta}\left(q, q\right) = 0) \land (\forall (q : Q), (\forall (r : Q), \operatorname{beta}\left(q, r\right) = 0) \Rightarrow q = 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/CubicHeisenbergPairing.native_bridge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The adjoint identities give descent in both variables and annihilate the quotient by three. Symmetry and the cubic orbit sum give skew symmetry modulo three; since two is invertible there, the pairing is alternating. A vector in the radical has Dx=3z by perfectness. Applying Dstar and cancelling three gives x=Dstar(z)=D(z+g(z)), proving the exact radical identity and quotient nondegeneracy. For the positive cube root of unity zeta, the Bakalov–Kac commutator in equations (4.43) and (4.44) is zeta raised to the negative of this ternary pairing.

This theorem constructs a conditional native paired quotient. It does not construct the actual fixed-point-free cubic Leech isometry, a central-extension ground representation, or the original four-coupon sewing. No quotient cardinality or finite-rank hypothesis is asserted.

## References

- Truth anchor: `D5/S3/QuadraticForms/CubicHeisenbergPairing.native_bridge`
- Truth anchor: `D5/S3/QuadraticForms/CubicHeisenbergPairing.perfect_mod_three_of_unimodular`
