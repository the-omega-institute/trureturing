using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves;

internal sealed class ThreeCornerColumnsDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/ThreeCornerColumns";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Independent three-corner columns",
        H("Independent three-corner columns"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("three-corner-positions-independent"),
                DeclarationHandle.Create(Module + ".threeCornerPositions_independent"),
                H("Positions with three occupied corners are independent"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix two deleted directions of a Huang-balanced cube support. " +
                        "Each retained position has four corners in the corresponding square.")),
                    Paragraph(Text("Three occupied corners in each of two neighboring columns " +
                        "share at least two labels. Adjacent shared labels give an occupied square. " +
                        "Opposite shared labels give a six-cycle by using the different " +
                        "middle corners in the two columns. Balanced supports exclude both cycles.")),
                    Paragraph(Text("This independent-set constraint bounds transverse edges by " +
                        "the independence number of the symmetric difference of the two binary " +
                        "fold syndromes. It supplies the geometric step in excluding small " +
                        "syndrome pairs in Hong–Wu–Xia Problem 2."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Graph/HypercubeCritical/BalancedCubeGirth"))
        ]));
}
