using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class FourDeletionPrimitiveDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/FourDeletionPrimitive.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A skew table of cyclic differences has an alternating edge primitive over any additive commutative group.",
        H("Integration of cyclic column differences"),
        Blocks(
            Node("primitive", "exists_alternating_column_primitive", "Alternating column primitive", DescribeRole.Theorem,
                "Let F be a table indexed by two cyclic columns, with F(i,i) and F(i,next i) zero. If the differences F(i,next j) − F(i,j) are skew in i and j, then there is a table B with zero diagonal and B(i,j) = −B(j,i) satisfying B(next i,j) − B(i,j) + B(i,next i) = F(i,j). Integrating the differences over two initial segments gives B. Cyclic telescoping handles the seam."))));

    private static DocumentBlock Node(string id, string declaration, string title, DescribeRole role, string text) =>
        Describe.Lean(DescribeId.Create("four-deletion-primitive-" + id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(text))), role);
}
