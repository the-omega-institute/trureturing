using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class CoreSizeGapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoreSizeGap.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The common core in the nineteen-point configuration cannot have three through seven points.",
        H("Excluding intermediate core sizes"),
        Blocks(
            Describe.Lean(DescribeId.Create("core-size-gap"),
                DeclarationHandle.Create(Prefix + "packing_core_size_gap"),
                H("A gap under the fourteen-unit excess bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Use the simultaneous extension structure from Research 23 and an excess budget of fourteen "
                    + "on the maximum-clique union. In each of the core and extension sets the two smallest "
                    + "excesses have a product lower bound from their common misses. For intermediate core sizes "
                    + "the remaining budget forces a point of zero excess in the rest of the union. The covered "
                    + "pair bound makes this point an additional miss of the cheapest extension point, and "
                    + "when needed of the second cheapest as well. This violates either the degree count or "
                    + "the common-miss bound."))), DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoveredCommonMisses")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PackingCommonMisses"))]));
}
