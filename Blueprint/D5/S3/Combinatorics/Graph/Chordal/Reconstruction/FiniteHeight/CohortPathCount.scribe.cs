using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.FiniteHeight;

internal sealed class CohortPathCountDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/CohortPathCount";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two exponential bounds for sums of initial products of nonnegative layer counts.",
        H("Counting predecessor-cohort paths"),
        Blocks(
            Paragraph(Text("Write F for the sum of the products over all nonempty initial segments of a list of natural numbers. The empty list contributes zero. If the first count is n, the recurrence is n times one plus the count for the remaining list.")),
            Result("cohort-path-count-three-halves", "cohort_path_count_le_three_halves",
                "The three-halves bound",
                "If the layer counts sum to at most h, then F is at most twice the difference between three halves to the power h and one."),
            Result("cohort-path-count-cube-root-three", "cohort_path_count_le_cube_root_three",
                "The cube-root-three bound",
                "If the layer counts sum to at most h, then F is at most three times the difference between three to the power h over three and one."),
            Paragraph(Text("Both estimates use induction on the list. For each base alpha, every positive integer n is at most alpha to the power n. The first three cases and the bound of four thirds on the ratio of consecutive integers from n equal to three onward give this inequality. With coefficient C equal to two or three, n plus C is at most n times C when n is at least two. A head count of one uses C times the difference between alpha and one at least one. A head count of zero ends the product sum.")))));

    private static DocumentBlock.Describe Result(string id, string declaration, string heading, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Theorem);
}
