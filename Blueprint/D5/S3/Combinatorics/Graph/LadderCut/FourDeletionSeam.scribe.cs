using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class FourDeletionSeamDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/FourDeletionSeam.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For n ≥ 5, the signed difference between the two forward diagonal evaluations propagates around the ladder.",
        H("Signed diagonal differences at the seam"),
        Blocks(
            Node("labels", "diagonalRow", "Propagated rail labels", DescribeRole.Definition,
                "Keep the rail label on even columns and exchange it on odd columns."),
            Node("difference", "diagonal_evaluation_signed_difference", "Constancy of the signed difference", DescribeRole.Theorem,
                "Assume cyclic differences for disjoint boundaries are skew and a meeting triangle has equal evaluations along its two diagonals. Away from the endpoints, the propagated true-minus-false difference equals the corresponding difference at column zero with third column two steps forward."),
            Node("odd", "diagonal_evaluation_row_independent", "Rail independence on the odd seam", DescribeRole.Theorem,
                "With zero values at the endpoint columns and the same skew and meeting identities, the odd seam forces the common signed difference to vanish. Thus both rail evaluations agree for every boundary and third column."))));

    private static DocumentBlock Node(string id, string declaration, string title, DescribeRole role, string text) =>
        Describe.Lean(DescribeId.Create("four-deletion-seam-" + id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(text))), role);
}
