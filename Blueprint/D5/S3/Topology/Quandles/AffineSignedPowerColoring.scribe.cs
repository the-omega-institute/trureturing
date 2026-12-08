using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Quandles;

internal sealed class AffineSignedPowerColoringDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Signed Artin powers in the affine two-strand coloring action.",
        H("Affine Coloring Counts at Signed Artin Powers"),
        Blocks(
            Describe.Lean(DescribeId.Create("closedcoloringzpowerquiv"),
                DeclarationHandle.Create("D5/S3/Topology/Quandles/AffineSignedPowerColoring.closedColoringZpowEquiv"),
                H("Fixed colorings at opposite powers"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual closed-coloring subtype at an integer power is equivalent to the subtype at its natural absolute power, by the identity on boundary colors. The braid action sends inversion to the inverse permutation, which fixes exactly the same colors."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("coloring-count-zpow"),
                DeclarationHandle.Create("D5/S3/Topology/Quandles/AffineSignedPowerColoring.coloring_count_zpow"),
                H("Count at every integer power"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A nonzero integer exponent gives the existing count at its positive absolute value. For exponent zero, the geometric sum is zero and its kernel is the whole color space, yielding q raised to twice the dimension of the color space."))), DescribeRole.Theorem))));
}
