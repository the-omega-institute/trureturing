using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SubsetSums;

internal sealed class ShentuCountsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SubsetSums/ShentuCounts.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/shentu2026a400093");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every term of Shentu’s sequence from the eighth onward exceeds its index.",
        H("A lower bound for Shentu’s subset counts"),
        Blocks(
            Describe.Lean(DescribeId.Create("shentu-prefix"),
                DeclarationHandle.Create(Prefix + "subsetPrefix"),
                H("Choosing indices"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At each step keep the preceding entries and append one weight. "
                    + "Prescribe the first seed terms by their indices. Each later weight counts "
                    + "subsets of the preceding indices whose weights sum to the new index. "
                    + "The finite table is zero outside its positive prefix."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("shentu-sequence"),
                DeclarationHandle.Create(Prefix + "shentu"),
                H("Shentu’s sequence"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("OEIS A400093, revision 11, lines 5 and 6, takes seed three. "
                    + "The sequence begins 1, 2, 3, 1, 2, 5, 6, 10. "
                    + "Indices one and four both carry weight one and can be chosen independently."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("shentu-lower-bound"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The strict lower bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every natural n at least eight, a(n) exceeds n. "
                    + "For a prefix of total weight S, count subsets by sum. Near the middle "
                    + "each coefficient exceeds the distance to the nearer end of the support. "
                    + "A second estimate compares each coefficient with the cumulative count below it. "
                    + "Together the estimates put the next weight above its index and at most S/3. "
                    + "Adding its translate preserves both estimates. The induction starts after "
                    + "sixteen weights, which are recomputed from the defining recurrence."))),
                DescribeRole.Theorem, new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("oeis-a400093-shentu-subset-counts"),
                    ResolutionKind.Proved)),
            Describe.Lean(DescribeId.Create("oeis-a400093-superpolynomial"),
                DeclarationHandle.Create(Prefix + "superpolynomial"),
                H("Growth beyond every fixed positive power"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each positive real d and each real B, the count exceeds "
                    + "B times the index raised to d at every sufficiently large index. "
                    + "A weighted generating function bounds the total weight of a short prefix. "
                    + "From each pair after the first sixteen positions in that prefix, reserve "
                    + "the heavier one for completing sums. Every subset of the remaining free "
                    + "positions extends to a sum equal to the index, giving the required growth."))),
                DescribeRole.Theorem, new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("oeis-a400093-superpolynomial"),
                    ResolutionKind.Proved)),
            Describe.Lean(DescribeId.Create("shentu-sharp-ratio"),
                DeclarationHandle.Create(Prefix + "sharpBound"),
                H("The optimal ratio from index 78"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("From index 78 the maximum ratio of consecutive counts is "
                    + "2455/2342. The counts at indices 82 and 83 are 2342 and 2455. "
                    + "A signed coefficient inequality gives the upper bound for every index "
                    + "in the stated range."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("oeis-a400093-successive-ratio"),
                DeclarationHandle.Create(Prefix + "ratioResult"),
                H("A uniform bound on successive terms"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("From index 78 the eighth power of each next count is at most "
                    + "three halves of the eighth power of the current count. Apply the sharp "
                    + "bound above and compare the eighth powers of the two integers. "
                    + "The proof controls a signed difference of adjacent coefficients. "
                    + "A margin in the middle of each row absorbs the translated deficits from "
                    + "small degrees. The induction starts with a checked row of thirty weights."))),
                DescribeRole.Theorem, new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("oeis-a400093-successive-ratio"),
                    ResolutionKind.Proved))), []));
}
