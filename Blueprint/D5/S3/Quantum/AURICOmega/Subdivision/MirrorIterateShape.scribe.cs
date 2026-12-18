using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorIterateShapeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorIterateShape.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Over a field of characteristic zero, with m the minimal polynomial of mu over Q, d its degree, h(s) = mu s + 2 and k >= 1, the corner iterate h^k(1) has an even numerator over an odd denominator exactly when mu has, or k = d and m = W_d - r with m_0 of that kind, or k = d + 1 and (X - c) m = W_(d+1) - W_(d+1)(c) with c of that kind; in the two shapes h^k(1) equals 2 - m_0 and h_c^(d+1)(1).",
        H("Two-adic corner iterates and the shape of the minimal polynomial"),
        Blocks(
            Paragraph(Text(
                "Let K be a field of characteristic zero and mu an element of K. Write m = m_0 + m_1 X + ... for the minimal polynomial of mu over Q and d for its degree; m is monic of degree d >= 1 when mu is algebraic over Q, and m = 0, d = 0 otherwise. " +
                "Write h(s) = mu s + 2, u_k = h^k(1), and for rational c write h_c(s) = c s + 2. " +
                "Say that x satisfies E(x) when b x = a for some even integer a and odd integer b; for x in Q this says that the reduced numerator of x is even, that is, x has positive 2-adic valuation or x = 0. " +
                "Let W_0 = 1 and W_(k+1) = X W_k + 2 in Z[X]; for k >= 1, W_k = X^k + 2 X^(k-1) + ... + 2 X + 2, and u_k = W_k(mu).")),
            Paragraph(Text(
                "The question. On the mirror line the corner step has the backward branch h with mu = 1 / lam, and the third branch of the classification preregistered in issue 45407 consists of the addresses c^j(u_k) with c(s) = 2 / (s + 1) and the corner readbacks u_k = h^k(1). " +
                "That classification ranges over all natural k, so listing the exceptions of one multiplier asks, for every k, whether u_k is rational. " +
                "This module answers when u_k satisfies E: the answer depends only on m, and in the two shapes it involves only k = d and k = d + 1.")),
            Describe.Lean(
                DescribeId.Create("mirror-iterate-two-adic-shape"),
                DeclarationHandle.Create(Module + "iterate_two_adic_iff_shape"),
                H("Two-adic iterates and the shape of the minimal polynomial"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let K be a field of characteristic zero, mu in K and k >= 1. The theorem is the conjunction of two value formulas and an equivalence. " +
                        "Values, without any 2-adic condition: if k = d and m_i = 2 for 1 <= i < k, then u_k = 2 - m_0; if k = d + 1 and m_i = h_c^(k-1-i)(1) for all i < k, with c rational, then u_k = h_c^k(1). " +
                        "Equivalence: E(u_k) holds if and only if one of three branches holds: (1) E(mu); (2) k = d, m_i = 2 for 1 <= i < k, and E(m_0); (3) k = d + 1 and there is a rational c with E(c) and m_i = h_c^(k-1-i)(1) for all i < k. " +
                        "In branch (2) the shape says m = W_d - r with r = 2 - m_0; in branch (3) it says (X - c) m = W_(d+1) - r with r = h_c^(d+1)(1) = W_(d+1)(c); in both cases r is the value of u_k. " +
                        "In branch (1) mu is rational and k is arbitrary. The branches may overlap: for d = 1 the shapes at k = 1 and k = 2 are instances of branch (1).")),
                    Paragraph(Text(
                        "The two conjuncts do not imply each other. The reverse direction of the equivalence uses the values, but the values also hold for shapes without the 2-adic condition (example 4 below), and the values say nothing about the forward direction. " +
                        "The carrier is any field of characteristic zero; no order or completeness is used. On the mirror line K = R and mu = 1 / lam; for lam = 0 the Lean value of 1 / lam is 0, and both sides of the equivalence hold, since u_k = 2 for k >= 1 and E(0) holds with a = 0, b = 1.")),
                    Paragraph(Text(
                        "Proof of the values. If k = d >= 1, m is not 0, so mu is algebraic over Q and m is monic of degree d; comparing coefficients, m = W_d - (2 - m_0), and evaluating at mu, where m vanishes, gives u_d = 2 - m_0. " +
                        "If k = d + 1 and m_i = h_c^(d-i)(1) for i <= d, comparing coefficients gives (X - c) m = W_(d+1) - h_c^(d+1)(1): the coefficient of X^(i+1) on the right side is m_i - c m_(i+1), which is h_c^(d-i)(1) - c h_c^(d-i-1)(1) = 2 for i < d and m_d = 1 for i = d, and the constant term is -c m_0 = 2 - h_c^(d+1)(1). Evaluating at mu gives u_(d+1) = h_c^(d+1)(1). The hypothesis at i = d gives m_d = 1, so this case needs no separate integrality argument.")),
                    Paragraph(Text(
                        "Transfer lemma. For x in K with b x = a, a even and b odd, b^k h_x^k(1) is an even integer for k >= 1, by induction from b^(k+1) h_x^(k+1)(1) = (b x) (b^k h_x^k(1)) + 2 b^(k+1); since b^k is odd, E(h_x^k(1)) follows. " +
                        "Conversely, for rational x = alpha / beta in lowest terms, beta^k h_x^k(1) = N_k with N_0 = 1 and N_(k+1) = alpha N_k + 2 beta^(k+1). If b h_x^k(1) = a with a even and b odd, then b N_k = a beta^k; an odd alpha would make N_k odd, the left side odd and the right side even. So alpha is even and, by lowest terms, beta is odd: E(x).")),
                    Paragraph(Text(
                        "Proof of the reverse direction. Branch (1) is the transfer lemma in K. Branch (2): u_d = 2 - m_0, and b m_0 = a gives b u_d = 2b - a, which is even. Branch (3): u_(d+1) = h_c^(d+1)(1), and the transfer lemma in Q applied to c gives E of this rational number, which is cast to K.")),
                    Paragraph(Text(
                        "Proof of the forward direction. Let b u_k = a with a even, b odd and k >= 1. " +
                        "Step 1: u_k = r = a / b is rational and V = W_k - r is a monic rational polynomial of degree k with V(mu) = 0, so mu is integral over Q, m is monic, d >= 1 (minpoly.natDegree_pos), m divides V (minpoly.dvd) and d <= k. " +
                        "Step 2: if d = 1, mu is rational (minpoly.natDegree_eq_one_iff), u_k is the cast of the rational h_mu^k(1), and the transfer lemma in Q gives E(mu): branch (1). " +
                        "Step 3: let d >= 2. The integer polynomial T_0 = b W_k - a has degree k, leading coefficient b and root mu. Its integral normalization M (Polynomial.integralNormalization) is monic of degree k with root nu = b mu (monic_integralNormalization, integralNormalization_aeval_eq_zero), and M_i = (T_0)_i b^(k-1-i) for i < k (integralNormalization_coeff_ne_natDegree), that is M = Y^k + 2b Y^(k-1) + ... + 2b^(k-1) Y + b^(k-1) (2b - a). " +
                        "So nu is integral over Z; its minimal polynomial g over Z is monic and divides M because Z is integrally closed (minpoly.isIntegrallyClosed_dvd), M = g S with S monic. " +
                        "The degree e of g equals the degree of the minimal polynomial of nu over Q (minpoly.isIntegrallyClosed_eq_field_fractions'), which is m.scaleRoots b (IsIntegrallyClosed.minpoly_smul) of degree d (Polynomial.natDegree_scaleRoots). So e = d >= 2 and S has degree f = k - d. " +
                        "Step 4: modulo 2, every coefficient of M below the leading one is even because a is even, so M is congruent to Y^k. In (ZMod 2)[Y] the trailing degree is additive under multiplication (Polynomial.natTrailingDegree_mul), so the trailing degrees of g and S modulo 2 add up to k while they are at most e and f; hence they equal e and f, and every coefficient of g and of S below the leading one is even. " +
                        "Step 5: modulo 4, if f >= 2 then k >= 4 and the linear coefficient 2 b^(k-1) of M is congruent to 2 modulo 4 since b is odd, while it equals g_0 S_1 + g_1 S_0 (Polynomial.mul_coeff_one), a product sum of four even numbers, divisible by 4. So f <= 1 and k is d or d + 1. " +
                        "Step 6: if k = d, V = m (Polynomial.eq_of_monic_of_dvd_of_natDegree_le), which gives the shape and m_0 = 2 - a / b, so b m_0 = 2b - a: branch (2). If k = d + 1, V = m (X - c) for a rational c, comparing coefficients downward from m_d = 1 gives m_i = h_c^(d-i)(1), the second value gives u_(d+1) = h_c^(d+1)(1), and the transfer lemma in Q applied to c gives E(c): branch (3).")),
                    Paragraph(Text(
                        "Necessity and strength. " +
                        "(1) The hypothesis k >= 1 cannot be dropped. For mu = 2 and k = 0, u_0 = 1 does not satisfy E, while branch (1) holds with 1 * 2 = 2 (exact computation). The two facts it rests on are compiled over ULift Q in rejected_law of the Reg file of this module, Reg/D5/S3/Quantum/AURICOmega/Subdivision/MirrorIterateShape.lean, where the count of the left-side value is read as 0 at mu = 2 and k = 1; the statement at k = 0 itself is not compiled in this repository. The values need the hypothesis as well: for a transcendental mu and k = 0 = d, u_0 = 1 while 2 - m_0 = 2 (hand derivation, not compiled in this repository). " +
                        "(2) The even numerator on the left side cannot be weakened to an odd denominator: for a root of X^2 + X - 1, u_6 = 5 with k = d + 4 (exact computation, not compiled in this repository). Nor can it be weakened to a nonzero 2-adic valuation: for a root of 8X^2 + 12X - 1, u_4 = 139/64 with k = d + 2 (exact computation, not compiled in this repository). " +
                        "(3) Both shapes occur. For a root of X^2 + 2X - 2, u_2 = 4 with k = d and m_0 = -2. For a root of X^3 + 2X - 2, u_4 = 6 with k = d + 1 and c = -2, where m = (X^4 + 2X^3 + 2X^2 + 2X - 4) / (X + 2) (exact computation, not compiled in this repository). " +
                        "(4) The 2-adic conditions on the right side cannot be dropped. X^2 + 2X + 3/2 has the shape of branch (2), and u_2 = 1/2 does not satisfy E. X^3 + 3X^2 + 5X + 7, which has one real root, has the shape of branch (3) with c = 1, and u_4 = 9 does not satisfy E. In both examples the values still hold (exact computation, not compiled in this repository). " +
                        "(5) Branch (1) cannot be dropped and k is unbounded in it: for mu = 2, u_k = 3 * 2^k - 2, that is 4, 10, 22, 46, ..., all satisfying E (exact computation, not compiled in this repository). " +
                        "(6) The general carrier has content. Branch (3) with d = 2 does not occur over R: m = X^2 + (c + 2) X + (c^2 + 2c + 2) has discriminant -3c^2 - 4c - 4 < 0 for every real c. Over C it occurs: X^2 + 4X + 10 with c = 2 gives u_3 = 22 (hand derivation, not compiled in this repository).")),
                    Paragraph(Text(
                        "Consequences that are not declarations of this module. " +
                        "(a) Suppose every integer polynomial vanishing at mu = 1 / lam has an even constant term, k >= 1, and c^j(u_k) is rational for some j, where c(s) = 2 / (s + 1). Then d = 1, or d >= 2 and m has the shape of branch (2) with k = d or the shape of branch (3) with k = d + 1. The derivation uses that c^j(x) rational forces x rational, that the hypothesis applied to b' W_k - a', with u_k = a' / b' in lowest terms and constant term 2b' - a', makes a' even and so gives E(u_k), and that branch (1) means d = 1; this derivation from the theorem of this module is compiled in a draft outside this repository. " +
                        "If instead every integer polynomial vanishing at mu has an even linear coefficient, the alternative d = 1 does not occur: for mu = a / b in lowest terms, the linear coefficients of b X - a and X (b X - a) are b and -a, which are not both even (hand derivation, not compiled in this repository). " +
                        "(b) For lam > 0 under the linear-coefficient condition, the third branch of the classification preregistered in issue 45407 only needs u_d and u_(d+1) to be checked (hand derivation, not compiled in this repository). " +
                        "(c) The exceptional multipliers are explicit (hand derivation, not compiled in this repository): those with k = d are the irrational roots of W_d(X) = r with E(r) and W_d - r irreducible, and those with k = d + 1 are the roots of (W_(d+1)(X) - W_(d+1)(c)) / (X - c) with E(c) and this quotient irreducible.")),
                    Paragraph(Text(
                        "Relation to adjacent work. W_k is the first component of the polynomial pair that the module preregistered in issue 45423 attaches to the word of k corner steps from the seed (1, 2) (hand derivation, not compiled in this repository; that module is not part of this repository). " +
                        "The classification preregistered in issue 45407 uses this theorem for its third branch; that classification is not part of this repository.")),
                    Paragraph(Text(
                        "Literature. The maps h and c are defined in this repository and the statement of this module is derived in this repository. " +
                        "Adjacent work was checked as follows. Of Roberts and Vivaldi, Arithmetic exponents in piecewise-affine planar maps, the first three pages were read: the objects are planar piecewise affine maps with rational parameters, and the results concern the growth of heights and p-adic exponents along rational orbits; the statement of this module does not occur there. " +
                        "Of Jones and Levy (arXiv:1603.00673, eventual stability of backward orbits of rational functions), Sookdeo (arXiv:0808.2679, integer points in backward orbits) and Juul (arXiv:2302.11736, Galois groups of backward orbits of critical points) only the abstracts were read; the abstracts do not state this result, and the full texts were not read. " +
                        "Not finding a source does not show that none exists. No novelty is claimed."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statement: the theorem is content. Its escape content is the bound k <= d + 1 under E(u_k) and d >= 2, carried by the divisibility of the integral normalization of b W_k - a by the minimal polynomial of b mu over Z, the factorization modulo 2 and the comparison of the linear coefficient modulo 4; the private helpers of the module (W, V and their coefficients, the comparison of coefficients for (X - c) m, the two values, the two directions of the transfer lemma and the degree bound) are each used on the proof of this theorem.")))));
}
