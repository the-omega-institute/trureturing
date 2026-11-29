using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.HeapDiscrepancy;

internal sealed class AdjacentDepthRatiosDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/HeapDiscrepancy/AdjacentDepthRatios";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much does an adjacent carry-depth change tell us about the original primary factor?",
        H("Recovering depth and exponent from adjacent partner ratios"),
        Blocks(
            Paragraph(Text("Let k be the original exponent, t its residual depth, and n = k − t positive. " +
                "Increasing the depth by one preserves k. In the four-coordinate carry family, " +
                "the ratios of the consecutive one-partner and two-partner local count numerators " +
                "give two rational observations. The formulas depend only on the base p, t and n.")),
            Describe.Lean(DescribeId.Create("adjacent-depth-ratios-injective"),
                DeclarationHandle.Create(Module + ".readings_injective"), H("Joint identification at fixed base"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every fixed natural base p of at least two, equal values of both " +
                    "ratios force equal depths t and equal remaining exponents n, recovering k = t + n. " +
                    "Suppose two candidates have remaining exponents n greater than r. With " +
                    "B(u) = p + (p−1)u, the first ratio forces B(u) greater than p to the r minus one, " +
                    "and hence at least r + 1. The second forces (p+1) times p to the u minus one " +
                    "below r, although this integer is at least B(u). For equal remaining exponents " +
                    "the first ratio already determines the initial depth."))))),
        []));
}
