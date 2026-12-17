using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class PencilSaturationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilSaturation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Full points force zero intersection surplus at ten misses.",
        H("Summing replications over a pencil"),
        Blocks(
            Describe.Lean(DescribeId.Create("pencil-saturation"),
                DeclarationHandle.Create(Prefix + "pencil_saturation"),
                H("A gap in block replication sums"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A disjoint partner bounds the replication sum on a block by the block count "
                    + "plus nine. Summing over a full point forces equality on every incident block. "
                    + "Without a full point a block falls short by at least three. The total shortfall "
                    + "through the chosen point equals the intersection surplus, which is at most two. "
                    + "It must therefore vanish."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/MateSurplus"))]));
}
