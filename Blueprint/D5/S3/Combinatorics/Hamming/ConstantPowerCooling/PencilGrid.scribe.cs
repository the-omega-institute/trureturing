using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class PencilGridDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilGrid.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two-pencil incidence constraints allow at most 56 full points.",
        H("Full points in the pencil grid"),
        Blocks(
            Describe.Lean(DescribeId.Create("pencil-grid-bound"),
                DeclarationHandle.Create(Prefix + "pencil_grid_bound"),
                H("Counting full points on and off the grid"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Assume the residual block incidence and miss constraints from Research 23. "
                    + "If a row avoids the residual block, the number of full points outside the grid "
                    + "is at most the number of columns. Exchange rows and columns for the opposite case. "
                    + "When all fourteen lines meet the block, count double incidences among its eleven "
                    + "points and account for the possible shared block. Equality at 56 requires a full "
                    + "point at every grid position."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ResidualBlock"))]));
}
