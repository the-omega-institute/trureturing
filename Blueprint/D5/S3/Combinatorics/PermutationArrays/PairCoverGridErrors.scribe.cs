using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PermutationArrays;

internal sealed class PairCoverGridErrorsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/PermutationArrays/PairCoverGridErrors.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a finite set of selected cells and a finite indexed family of matchings that cover the selected pairs on distinct rows and columns, zero total report errors are possible exactly when the selected cells lie in one row or column. A second case becomes possible with one error.",
        H("Zero- and One-Error Reports for Grid Matchings"),
        Blocks(
            Describe.Lean(DescribeId.Create("grid-apart"),
                DeclarationHandle.Create(Owner + "Apart"), H("Different rows and columns"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two cells are apart if their first coordinates differ and their second coordinates differ."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("grid-one-line"),
                DeclarationHandle.Create(Owner + "OneLine"), H("Single line"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Either every selected pair shares its row or every selected pair shares its column. This includes the empty selection."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("grid-matching-report"),
                DeclarationHandle.Create(Owner + "HasReport"), H("Reports and total errors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At each index the report marks at most one cell of the matching. The error is the sum of the sizes of the symmetric differences between these marks and the selected cells in each matching."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("grid-exceptional-pair"),
                DeclarationHandle.Create(Owner + "Exceptional"), H("One pair at one index"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("There is a unique unordered selected pair on distinct rows and columns, and exactly one index contains both cells. Repeated matchings count at each of their indices."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("grid-report-low-error"),
                DeclarationHandle.Create(Owner + "low_error_iff"), H("Exact classification"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Assume each matching restricted to the selection has no two cells in the same row or column, and every selected pair on distinct rows and columns appears together at some index. For a budget of zero or one, a report is possible exactly for a single line or, at budget one, the exceptional pair case with at most three selected cells.")),
                    Paragraph(Text("A matching containing k selected cells costs at least k−1 errors when k is positive. This cost is attained by marking one of those cells, with an empty report when k is zero. With a feasible budget of at most one, a pair on distinct rows and columns consumes the budget at its containing index. That matching contains exactly those two selected cells, and all other indices contain at most one.")),
                    Paragraph(Text("If every pair shares a coordinate, all selected cells lie on one line. If there is a unique pair on distinct rows and columns, every further selected cell shares a row or column with each endpoint and must be one of the other two corners of their rectangle. Those two corners are also on distinct rows and columns, so at most one can be selected."))),
                DescribeRole.Theorem))));
}
