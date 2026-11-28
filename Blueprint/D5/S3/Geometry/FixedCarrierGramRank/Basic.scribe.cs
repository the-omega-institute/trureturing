using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FixedCarrierGramRank;

internal sealed class FixedCarrierGramRankBasicDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/FixedCarrierGramRank/Basic.";

    private static DocumentBlock Definition(string id, string name, string title, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Definition);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "What conditions define a rational kernel with a uniform real Gram-rank budget?",
        H("Rational kernels and finite real Gram matrices"),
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
                "For a finite tuple p and rational coefficient vector a, the form is "
                + "the sum over i, j of aᵢ K(pᵢ, pⱼ) aⱼ."),
            Describe.Lean(DescribeId.Create("thm-fixed-carrier-reflected-gram-quadratic"),
                DeclarationHandle.Create(Owner + "reflected_gram_quadratic"),
                H("The four-point reflected Gram form"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let K be any symmetric, simultaneously translation-invariant "
                    + "rational kernel with unit diagonal on an additive commutative group. On the "
                    + "tuple (0, g, h, g − h) and coefficients (1, −1, −c, c), its quadratic form "
                    + "equals 2(1 − K(0, g)) − 4c(K(0, h) − K(g, h)) + 2c²(1 − K(0, g − 2h))."))),
                DescribeRole.Theorem)),
        []));
}
