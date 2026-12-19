using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.ExpandedChain;

internal sealed class SuppressionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A dart continues along the unique nonreversing edge at a degree-two head. A branch is a vertex of degree at least three.",
        H("Degree-two continuation"),
        Blocks(
            Describe.Lean(DescribeId.Create("continuation"),
                DeclarationHandle.Create(Prefix + "continuation"), H("The partial continuation bijection"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Darts arriving at degree-two vertices biject with darts departing from them. Its inverse reverses the dart, continues through the degree-two vertex, and reverses the result."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("advance-hits-branch"),
                DeclarationHandle.Create(Prefix + "advance_hits_branch"), H("Every dart reaches a branch"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Suppose the finite simple graph is connected, has minimum degree two and has a branch. Then iterating degree-two continuation from any dart reaches a branch head. Finiteness makes continuation surjective on the trapped darts. Their tails would contain both neighbors of each tail and thereby contain the branch."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("branch-card-bounds"),
                DeclarationHandle.Create(Prefix + "branch_card_bounds"), H("The degree excess bounds the branch count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the minimum degree is two or greater and there are more edges than vertices, the number of branches lies between one and twice the edge surplus, inclusive."))), DescribeRole.Theorem))));
}
