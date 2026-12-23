using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FlattenedFubini;

internal sealed class FixedRearrangementsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/FlattenedFubini/FixedRearrangements";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fixed-content rearrangements in the four classes", H("Fixed-content rearrangements in the four classes"),
        Blocks(
            Paragraph(Text("Question (7) of Barrese, Elder, Harris and Simpson asks for rearrangements of a content admitting a strict-run, strict-leader ranking. Use the ordered occupied ranks as the alphabet. Their order agrees with the displayed competition ranks, given by one plus the number of occurrences at smaller labels. Distinct words represent distinct value rearrangements.")),
            Paragraph(Text("The original paper, Theorems 3.6 and 5.1, supplies the unmarked fixed-content totals for weak leaders with weak and strict runs respectively. Run polynomials of strictly flattened Fubini rankings, manuscript at commit 3ea72b8faa21200ed178b328ed83138dc21c9416, supplies the strict-class strict-run marginal. The joint refinement and actual class differences retain both run counts on each word.")),
            Node("fixedCoeff_eq_card", "Joint fixed-content coefficient",
                "For every nonnegative content f on the finite ordered alphabet, either run comparison c, either leader comparison d, and natural run counts s and t, the finite transfer coefficient at content f and bidegree (s,t) is the number of distinct value words of content f flattened under (c,d) with exactly s strict runs and t weak runs. The transfer sums paths of at most the total content length. The empty path contributes only at zero content and bidegree (0,0)."),
            Node("fixedCoeff_sub_eq_card_added", "Words admitted by relaxation",
                "If each comparison is retained or relaxed from strict to weak, subtract the original coefficient from the relaxed coefficient at the same content and bidegree. The result counts actual words in the relaxed class that fail the original flattening predicate. A relaxation of run order removes some leaders at ties and hence preserves the required comparison on the remaining leaders."),
            Paragraph(Text("Starting in the strict-run, strict-leader class specializes the class-difference formula to each relaxation. Labeling repeated occurrences independently multiplies the count by the product of the multiplicity factorials. These deductions and the mixed-class intersection inventory are developed in the written solution to question (7)."))
        ), []));

    private static DocumentBlock Node(string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create("behs-fixed-" + declaration.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
