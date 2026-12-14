using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class ShadowExtensionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ShadowExtension.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The common core and the exterior of all maximum cliques admit the same extension.",
        H("Simultaneous extension in a pair-avoiding shadow"),
        Blocks(
            Describe.Lean(DescribeId.Create("shadow-common-extension"),
                DeclarationHandle.Create(Prefix + "shadow_common_extension"),
                H("Extending the core and exterior together"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take an r-uniform family on 2r + 1 vertices avoiding each pair. Assume its shadow "
                    + "has clique number r + 1. For each exterior vertex choose a largest tight core block "
                    + "containing a fixed core point whose exterior witness omits the vertex. Strict expansion "
                    + "makes overlapping blocks merge. Two such divisions of the core separate a common pair. "
                    + "Avoiding this pair forces both exterior vertices into one member. Completing its part "
                    + "in the maximum-clique union with the core gives a maximum clique. Majority gluing "
                    + "then provides one extension for all exterior vertices, as proposed in Research 23."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shadow-common-extension-nineteen"),
                DeclarationHandle.Create(Prefix + "shadow_common_extension_19"),
                H("A nine-clique through all exterior vertices"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For nine-sets on nineteen vertices with shadow clique number ten, the vertices outside "
                    + "every ten-clique extend to a nine-clique. The same added vertices extend the common core "
                    + "to a ten-clique. The two cliques can overlap and the nine-clique need not be an original "
                    + "member."))), DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoreExpansion")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliqueMajority"))]));
}
