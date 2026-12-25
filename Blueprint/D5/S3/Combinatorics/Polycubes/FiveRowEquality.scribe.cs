using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class FiveRowEqualityDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "FiveRowEquality";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equality in the five-row rectangular rounding bound",
        H("Equality in the five-row rectangular rounding bound"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rectangle-exceptional-shape-iff"),
                DeclarationHandle.Create(Module + ".rectangle_exceptional_shape_iff"),
                H("The sharp loss has exactly one oriented fractional pattern"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let distance and radius be natural numbers and let a nonempty family of at most five feasible positive sets cover every feasible positive set by inclusion. Fix a maximizing extreme point of the real grouped score polyhedron. Write U for its score and P for the best score on the original parity grid.")),
                    Paragraph(Text("Subtract the lower endpoint from each mixed-group coordinate and halve the difference. For each fractional coordinate, orient from its nearest integer toward the point. The loss U minus P is seven thirds if and only if four coordinates are fractional, the distances to their nearest integers can be ordered as one sixth, one third, one third, and one third, and the five cover rows have oriented coefficients --++, -+-+, -++-, +---, and ++++ after a permutation of the rows, where plus denotes one and minus denotes minus one.")),
                    Paragraph(Text("Affine normalization preserves the real maximizing vertex. Exact membership compression identifies the normalized integer thresholds with the original-grid thresholds. The strict corner test gives the necessity, and the signed inward moves at the recognized face give the converse."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FiveRowEqualityCorner")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FiveRowEqualityEndpoint")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FiveRowVertex")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FourRowEvenRadius")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "MembershipParityFill")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FiveRowSharpRounding"))
        ]));
}
