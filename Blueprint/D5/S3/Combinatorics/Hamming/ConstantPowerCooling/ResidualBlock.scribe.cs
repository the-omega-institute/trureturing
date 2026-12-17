using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class ResidualBlockDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ResidualBlock.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two exterior pencils leave a unique block containing all residual misses.",
        H("A unique residual block"),
        Blocks(
            Describe.Lean(DescribeId.Create("unique-residual-block"),
                DeclarationHandle.Create(Prefix + "unique_residual_block"),
                H("Counting the blocks outside both pencils"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Among sixteen blocks the two pencils have exactly one common block by linearity. "
                    + "Their combined excess is at least four, leaving at least one block outside both. "
                    + "Every such block contains the same two distinct residual misses, so linearity "
                    + "allows just one. Counting the union gives combined excess four."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking"))]));
}
