using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class FreeInvolutionExtensionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FreeInvolutionExtension.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A free involution gives an extension at a point of replication ten.",
        H("Deriving the pencil conditions"),
        Blocks(
            Describe.Lean(DescribeId.Create("free-involution-extension"),
                DeclarationHandle.Create(Prefix + "free_involution_extension"),
                H("Disjoint mates and ten misses"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A free involution pairs all points of any invariant set, so no eleven-set "
                    + "is invariant. Linearity then makes each block disjoint from its image. "
                    + "The marked point and its mate each lie in ten blocks. Each of the ten "
                    + "other misses lacks both its own mate and the marked point as neighbors, "
                    + "so its replication is at most ten. The pencil extension now applies."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilExtension"))]));
}
