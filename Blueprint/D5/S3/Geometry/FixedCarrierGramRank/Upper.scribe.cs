using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FixedCarrierGramRank;

internal sealed class FixedCarrierGramRankUpperDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/FixedCarrierGramRank/Upper.";

    private static DocumentBlock Definition(string id, string name, string title, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Definition);

    private static DocumentBlock Result(string id, string name, string title, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which rational readings admit a Gram kernel of rank at most five on C₆ × ℤ?",
        H("The rank-five reading region on C₆ × ℤ"),
        Blocks(
            Definition("def-fixed-carrier-c6-times-z", "Carrier", "Cyclic and integer coordinates",
                "The fixed carrier G is the additive group (ℤ/6ℤ) × ℤ, with addition in each "
                + "coordinate. Its zero is (0, 0)."),
            Definition("def-fixed-carrier-gram-kernel", "IsGramKernel", "A uniform Gram-rank budget",
                "On a type with addition, a rational kernel K with natural-number budget r is "
                + "symmetric, takes values in [0, 1], and has K(x, y) = 1 exactly when x = y. It is invariant "
                + "under adding the same element on the right of both arguments. For every "
                + "finite tuple p, the real matrix with entries K(pᵢ, pⱼ) is positive "
                + "semidefinite and has rank at most r. The same r applies to every tuple, "
                + "including empty tuples and tuples with repeated points."),
            Definition("def-fixed-carrier-gram-kernel-with-zero", "IsGramKernelWithZero",
                "A kernel attaining zero",
                "A Gram kernel with budget r attains zero when some pair x, y has K(x, y) = 0."),
            Definition("def-fixed-carrier-gram-quadratic", "gramQuadratic", "The sampled Gram form",
                "For a finite tuple p and coefficients a in the scalar type of K, the form is "
                + "the sum over i of aᵢ times the sum over j of K(pᵢ, pⱼ) aⱼ. "
                + "The scalar operations used are commutative addition with zero and multiplication."),
            Describe.Lean(DescribeId.Create("thm-fixed-carrier-reflected-gram-quadratic"),
                DeclarationHandle.Create(Owner + "reflected_gram_quadratic"),
                H("The four-point reflected Gram form"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let K take values in a commutative ring and be invariant under "
                        + "adding the same element to both arguments in an additive commutative group. "
                        + "Every diagonal entry equals d = K(0, 0). Set s = g − h − h. On the tuple "
                        + "(0, g, h, g − h) with coefficients (1, −1, −c, c), the form equals "
                        + "2d − (K(0, g) + K(g, 0)) "
                        + "− 2c((K(0, h) − K(g, h)) + (K(h, 0) − K(h, g))) "
                        + "+ c²(2d − (K(0, s) + K(s, 0))).")),
                    Paragraph(Text("For a symmetric rational kernel with K(0, 0) = 1 this becomes "
                        + "2(1 − K(0, g)) − 4c(K(0, h) − K(g, h)) + 2c²(1 − K(0, s))."))),
                DescribeRole.Theorem),
            Paragraph(Text("Let G = (ℤ/6ℤ) × ℤ. Work in the rational quadratic algebra "
                + "with J² = −3 and let ζ = (1 + J)/2, of order six. For any unitary u, "
                + "the character χᵤ(k, n) = ζᵏuⁿ takes values in the unitary group "
                + "of this algebra.")),
            Result("thm-fixed-carrier-character-sub", "character_sub", "Differences of carrier points",
                "For any unitary u and points x, y in G, χᵤ(x − y) = χᵤ(x) / χᵤ(y)."),
            Result("thm-fixed-carrier-character-faithful", "character_faithful",
                "Exactly when the character separates points",
                "For any unitary u, χᵤ is injective if and only if u has infinite order. "
                + "If χᵤ(k, n) = 1, taking sixth powers gives u⁶ⁿ = 1. Infinite order "
                + "forces n = 0, and the exact order of ζ then forces k = 0. A nonzero "
                + "integer period of u would send a nonzero vertical point to 1."),
            Describe.Lean(DescribeId.Create("thm-fixed-carrier-uniform-rank-five"),
                DeclarationHandle.Create(Owner + "uniform_rank_five"),
                H("Exact realization of the three readings"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For rational t and d, seek a rational kernel K on G and "
                        + "points g, h in G with K(0, g) = t, K(0, h) = (1 + d)/2, "
                        + "K(g, h) = (1 − d)/2, and K(0, h) − K(g, h) = d. "
                        + "The kernel is symmetric, invariant under simultaneous translation, "
                        + "takes values in [0, 1], and equals one exactly on the diagonal. "
                        + "It has K(0, (3, 0)) = 0, and every finite real Gram matrix is "
                        + "positive semidefinite of rank at most five. Such K, g, and h "
                        + "exist exactly when 0 ≤ t and d² ≤ 1 − t.")),
                    Paragraph(Text("The lower bound on t comes from the kernel's range. "
                        + "For the other inequality, use the Gram quadratic form on "
                        + "0, g, h, g − h with coefficients 1, −1, −d, d. Symmetry and "
                        + "translation invariance give the value "
                        + "2(1 − t − d²) − 2d² K(0, g − 2h). Positivity and the "
                        + "nonnegative kernel values force d² ≤ 1 − t.")),
                    Paragraph(Text("For 0 < t and t + d² < 1, put g = (3, 2) and h = (0, 1). "
                        + "Choose a rational point (a, b) of a² + 3b² = 1 with a in the open "
                        + "interval from t/(1 − d) − 1 to 1 − t/(1 + d). The rational conic "
                        + "parametrization supplies such a point avoiding the five exceptional "
                        + "real coordinates −1, −1/2, 0, 1/2, 1. Thus u = a + bJ has "
                        + "nonintegral trace and infinite order. Put w = t/(1 − a²) and "
                        + "give Re χᵤ and the sign characters (−1)ᵏ and (−1)ᵏ⁺ⁿ the "
                        + "respective weights w, (1 − w + d − wa)/2, and (1 − w − d + wa)/2. "
                        + "The interval for a makes all three weights positive and their sum "
                        + "is one. Add one to the mixture at x − y and divide by two to obtain "
                        + "K(x, y). The constant, the two real coordinates of "
                        + "χᵤ, and the two signs give five real Gram coordinates. The positive "
                        + "weight on the faithful character makes the kernel separating. All "
                        + "three summands take value −1 at (3, 0), giving the common zero.")),
                    Paragraph(Text("On t + d² = 1 with admissible d, use the same g, h and "
                        + "the kernel (1 + C(k) R_d(n))/2 at displacement (k, n), where C(k) "
                        + "is the real coordinate of ζᵏ and R_d(n) is the real coordinate of "
                        + "the nth power of d + J′ in the algebra with J′² = −(1 − d²). "
                        + "The product of the two planar Gram factors has four coordinates. "
                        + "Adding the constant gives at most five. At t = 1 the readings force "
                        + "d = 0 and g = 0. Use the infinite-order lag u = (1 + 4J)/7 with "
                        + "weight 7/8 and the sign (−1)ᵏ⁺ⁿ with weight 1/8, sampling "
                        + "h = (0, 1). At t = 0 with −1 < d < 1, use g = (3, 0) "
                        + "and h = (0, 1). Choose a rational conic point with (d − 1)/2 < a < d "
                        + "avoiding the same five coordinates, give Re χᵤ weight (1 − d)/(1 − a), and "
                        + "give the sign (−1)ᵏ the remaining weight.")),
                    Paragraph(Text("The horizontal special cases use the finite values ζᵏ "
                        + "at lag zero inside the faithful character with lag generator "
                        + "(1 + 4J)/7. Use K(x, y) = (1 + Re χᵤ(x − y))/2. "
                        + "At t = 0 take g = (3, 0), with h = 0 for d = 1 and h = g "
                        + "for d = −1. At t = 3/4 the saturated contrasts d = 1/2 and "
                        + "d = −1/2 use (g, h) = ((5, 0), (1, 0)) and "
                        + "((1, 0), (2, 0)), respectively."))),
                DescribeRole.Theorem)),
        []));
}
