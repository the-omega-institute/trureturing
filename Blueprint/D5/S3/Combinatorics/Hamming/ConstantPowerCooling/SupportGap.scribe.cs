using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class SupportGapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SupportGap.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Edge counts in incidence supports.",
        H("Counting the second neighborhood"),
        Blocks(
            Describe.Lean(DescribeId.Create("support-gap"),
                DeclarationHandle.Create(Prefix + "support_gap"),
                H("The branching threshold"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Suppose every active row contains at least two columns, each used column belongs to another row, and two distinct rows share at most one column. A row of degree d has at least d distinct other rows meeting it. Summing degrees gives at least three times d edges. Below nine edges every active row has degree two, so the total is zero, six or eight. In a universe of 21 positions this leaves at most 13 complementary positions, or exactly 15 or 21."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorFactors"))]));
}
