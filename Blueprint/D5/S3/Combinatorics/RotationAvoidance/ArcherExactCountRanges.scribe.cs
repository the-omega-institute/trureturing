using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.RotationAvoidance;

internal sealed class ArcherExactCountRangesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/RotationAvoidance/ArcherExactCountRanges.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For decreasing pattern lengths one, two and at least five, the circular 1432 count is determined without splitting into rooted classes.",
        H("Circular 1432 Counts Outside Lengths Three and Four"),
        Blocks(
            Node("archer-exact-count-ranges-one", "Decreasing patterns of length one", "count_eq_formula_one",
                "For every positive n the count is zero. Any entry of the one-line permutation is a decreasing subsequence of length one."),
            Node("archer-exact-count-ranges-two", "Decreasing patterns of length two", "count_eq_formula_two",
                "For every positive n the count is one if n = 1 and zero if n is larger. Avoiding a decreasing pair "
                + "forces the one-line permutation to be the identity, which is a single cycle only on one label. "
                + "On that label there are too few entries for a cycle word to contain 1432."),
            Node("archer-exact-count-ranges-five", "Decreasing patterns of length at least five", "count_eq_formula_ge_five",
                "For every positive n and k at least five, a single cycle that avoids 1432 in every rotation of its "
                + "cycle word already avoids a decreasing subsequence of length k in one-line notation. The count is "
                + "the unrestricted circular 1432 count, 2^n + 1 - (2 * n + C(n, 3)). Here C(n, 3) is the binomial "
                + "coefficient, zero for n below three, and subtraction is truncated at zero.")), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))),
            DescribeRole.Theorem);
}
