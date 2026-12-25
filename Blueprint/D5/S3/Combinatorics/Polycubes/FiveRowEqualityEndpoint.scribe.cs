using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class FiveRowEqualityEndpointDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "FiveRowEqualityEndpoint";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exceptional face and its integer optimum",
        H("The exceptional face and its integer optimum"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("box-direction-sign"),
                DeclarationHandle.Create(Module + ".boxDirection_sign"),
                H("The translated box coordinate has a sign for its direction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The coordinate direction is always plus or minus one. For a fractional coordinate the positive direction goes from the nearer integer to the fractional coordinate. At an integral endpoint of a positive-width interval it goes into the box."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("recognized-face-has-sharp-gap"),
                DeclarationHandle.Create(Module + ".recognized_face_has_sharp_gap"),
                H("The exceptional maximizing face has sharp grid loss"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Consider a box with integer endpoints and five affine rows with integer constant terms. The point maximizes the minimum of the five rows, and all five rows attain that minimum at the point. The four fractional coordinates have nearest-integer distances one sixth, one third, one third, and one third. Oriented from the nearest integers toward the fractional coordinates, their five rows have signs --++, -+-+, -++-, +---, and ++++. Every other coordinate is at an endpoint of a positive-width interval and has a signed inward column.")),
                    Paragraph(Text("Assume the original grid optimum and the original score offset are integers. For every integer threshold, that threshold is at most the original grid optimum exactly when some integer point of the box reaches it on every row after the row value is doubled and the original score offset is added.")),
                    Paragraph(Text("At the nearest integer point for the four fractional coordinates, the row offsets relative to the floor of the normalized optimum are zero, zero, zero, one, and minus one. Row weights one, one, one, two, and one annihilate the four fractional columns. A positive-weight inward move could be combined with changes in the fractional coordinates to increase every row, contradicting optimality.")),
                    Paragraph(Text("A nonzero integer move in a negative-weight direction makes the weighted row sum too small to reach the floor. All zero-weight sign columns are the four fractional columns and their negatives, so their integer moves can be absorbed into those coordinates. The normalized grid attains one below the floor and the real optimum is one sixth above it. Restoring the original scale gives a loss of seven thirds."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FiveRowEqualityCorner"))
        ]));
}
