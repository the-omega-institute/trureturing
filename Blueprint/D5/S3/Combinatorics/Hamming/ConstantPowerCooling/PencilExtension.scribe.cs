using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class PencilExtensionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilExtension.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A saturated pencil admits two disjoint new eleven-sets.",
        H("Extending a packing with an involution"),
        Blocks(
            Describe.Lean(DescribeId.Create("pencil-extension"),
                DeclarationHandle.Create(Prefix + "pencil_extension"),
                H("The ten misses and their images"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every block through the mate hits the ten misses. Linearity makes those "
                    + "intersections disjoint, so they cover the ten-set. Zero surplus allows "
                    + "adjoining the marked point to the ten-set, and symmetry gives the same "
                    + "intersection bound for its image. The image contains the mate and hence "
                    + "cannot contain any of the ten misses."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilSaturation"))]));
}
