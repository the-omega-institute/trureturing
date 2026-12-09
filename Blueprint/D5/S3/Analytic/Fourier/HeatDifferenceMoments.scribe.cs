using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class HeatDifferenceMomentsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Fourier/HeatDifferenceMoments.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A lower bound for limiting weighted energy from two heat differences.",
        H("Heat-difference moments"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("heat-weight"),
                DeclarationHandle.Create(Prefix + "heatWeight"),
                H("Heat-difference quotient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a nonnegative real weight a and real parameter γ, the heat weight is the extended nonnegative real value of (1 − exp(−γa))/γ. For γ > 0 the quotient is nonnegative."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("weighted-moment"),
                DeclarationHandle.Create(Prefix + "weightedMoment"),
                H("Weighted squared norm"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a measure μ on the real line, an extended nonnegative weight w and a complex L² profile f, the moment is the extended integral of w(x)|f(x)|² against μ, using the L² representative."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("limiting-weighted-energy"),
                DeclarationHandle.Create(Prefix + "weightedMoment_add_le_liminf"),
                H("Lower bound for the sums of heat-difference moments"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let μ be a measure on the real line, let a and b be nonnegative real weights measurable almost everywhere for μ, and let f, g and all gₙ belong to complex L²(μ). Suppose gₙ converges strongly to g and γₙ is a sequence of positive real numbers tending to zero. The sum of the a-moment of f and the b-moment of g is at most the lower limit of the sums of the heat-weighted a-moment of f and the heat-weighted b-moment of gₙ, both evaluated at γₙ.")),
                    Paragraph(Text("Choose indices on which the sum approaches its lower limit, then extract a further subsequence along which the varying L² profile converges almost everywhere. The derivative of the exponential at zero gives the corresponding pointwise limits of both heat weights. Fatou's lemma applied to the sum of the two nonnegative integrands yields the bound.")),
                    Paragraph(Text("For Lebesgue measure, take a(ρ) = max(ρ, 0) and b(u) = u². An eventual upper bound B on the sum of the heat-difference integrals bounds their lower limit, so the same B bounds the sum of both limiting moments. This is the limiting weighted-energy step in the Dirichlet-trace argument. https://github.com/the-omega-institute/trureturing/issues/42110"))),
                DescribeRole.Theorem))));
}
