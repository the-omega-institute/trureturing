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
                    Paragraph(Text("For a symmetric kernel with K(0, 0) = 1 this becomes "
                        + "2(1 − K(0, g)) − 4c(K(0, h) − K(g, h)) + 2c²(1 − K(0, s))."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("thm-fixed-carrier-reflected-contrast-bound"),
                DeclarationHandle.Create(Owner + "reflected_contrast_bound"),
                H("The witness-level reflected contrast bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let a symmetric, translation-invariant kernel K on an additive "
                        + "commutative group take values in a linearly ordered field, with K(0, 0) = 1. "
                        + "Write t = K(0, g), d = K(0, h) − K(g, h), and s = K(0, g − 2h). "
                        + "Assume the Gram form on (0, g, h, g − h) is nonnegative on "
                        + "(1, −1, −c, c) for each scalar c. Then d² ≤ (1 − t)(1 − s). "
                        + "The hypothesis follows from positive semidefiniteness of the sampled matrix.")),
                    Paragraph(Text("Half the reflected Gram form is the polynomial "
                        + "(1 − t) − 2cd + c²(1 − s). Its nonnegativity gives a nonpositive "
                        + "discriminant by Mathlib's discrim_le_zero, including the linear case s = 1. "
                        + "At c = 0 it also gives t ≤ 1. If s ≥ 0, the product is at most 1 − t. "
                        + "If moreover d ≠ 0 and d² = 1 − t, cancellation of the positive factor "
                        + "d² forces s = 0."))),
                DescribeRole.Theorem),
            Paragraph(Text("Let G = (ℤ/6ℤ) × ℤ. Work in the rational quadratic algebra "
                + "with J² = −3 and let ζ = (1 + J)/2, of order six. For any unitary u, "
                + "the character χᵤ(k, n) = ζᵏuⁿ takes values in the unitary group "
                + "of this algebra.")),
            Result("thm-fixed-carrier-character-sub", "character_sub", "Differences of carrier points",
                "For any unitary u and points x, y in G, χᵤ(x − y) = χᵤ(x) / χᵤ(y)."),
            Describe.Lean(DescribeId.Create("thm-fixed-carrier-injective-mul-zpow"),
                DeclarationHandle.Create(Owner + "injective_mul_zpow_iff"),
                H("When integer-power translates separate points"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In any group G, let f be a family of basepoints indexed by a "
                        + "nonempty type I and let u lie in G. The map (i, n) ↦ f(i)uⁿ on "
                        + "I × ℤ is injective exactly when u has infinite order and "
                        + "f(i)⁻¹f(j) lies outside the subgroup generated by u for every "
                        + "distinct i and j. This subgroup condition says that the basepoints "
                        + "lie in distinct left cosets.")),
                    Paragraph(Text("A single basepoint detects every period of u. A collision "
                        + "between f(i)uⁿ and f(j)uᵐ gives f(i)⁻¹f(j) = uⁿ⁻ᵐ. "
                        + "Conversely, any equation f(i)⁻¹f(j) = uᵏ gives a collision "
                        + "between (i, k) and (j, 0). If the index type is empty, the map "
                        + "is injective for every u.")),
                    Paragraph(Text("In the additive group ℤ, take lag 1 and the two basepoints 0 "
                        + "and 1. The lag has infinite order and both (0, 1) and (1, 0) "
                        + "map to 1. A finite index type alone permits overlapping translates."))),
                DescribeRole.Theorem),
            Result("thm-fixed-carrier-character-faithful", "character_faithful",
                "Exactly when the character separates points",
                "For any unitary u, χᵤ is injective if and only if u has infinite order. "
                + "The six cyclic values are distinct and each relative difference has sixth "
                + "power one. For an infinite-order u, its cyclic subgroup contains no "
                + "nonidentity element of finite order. The product criterion therefore "
                + "gives faithfulness. In the weighted kernel, a reading of one forces the "
                + "character of the displacement to be one, and faithfulness identifies "
                + "the two points."),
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
                    Paragraph(Text("The kernel's range gives 0 ≤ t ≤ 1 and s ≥ 0 for "
                        + "s = K(0, g − 2h). Its four-point Gram form satisfies the "
                        + "reflected contrast theorem, so d² ≤ (1 − t)(1 − s) ≤ 1 − t. "
                        + "The reflected reading s belongs to the chosen kernel and points.")),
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
