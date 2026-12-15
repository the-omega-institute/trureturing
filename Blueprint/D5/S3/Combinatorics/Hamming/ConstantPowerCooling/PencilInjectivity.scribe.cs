using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class PencilInjectivityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilInjectivity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two matched pencils rule out repeated witnesses for a single missed point.",
        H("The two-center obstruction"),
        Blocks(
            Describe.Lean(DescribeId.Create("two-center-obstruction"),
                DeclarationHandle.Create(Prefix + "two_center_obstruction"),
                H("Local injectivity from disjoint partners"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At least two of the eleven misses remain after excluding eight points and "
                    + "one point on the residual block. At each diagonal point the two witness "
                    + "blocks have partners containing the same two distinct points. Linearity "
                    + "identifies the partners and matching uniqueness identifies the witness "
                    + "blocks. Two diagonal points then force both witnesses onto the residual block."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilMatching"))]));
}
