using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Digits;

internal sealed class HarshadBaseTwentyFourDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/Digits/HarshadBaseTwentyFour";
    private const string Summary =
        "From 1, the longest base-24 Harshad path has 27 edges (28 terms), and no infinite legal sequence exists.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Digit/peet2026harshad");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Summary,
        H("The longest base-24 Harshad sequence from 1 has 28 terms"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("harshad-base-twenty-four-result"),
                DeclarationHandle.Create(Module + ".result"),
                H("Sharp path length and termination"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "A legal step takes a positive parent to a distinct child whose base-24 digit sum "
                        + "divides the child and whose exact quotient is the parent. A finite path starts at 1. "
                        + "There is a legal path with 27 edges, every legal finite path has at most 27 edges, "
                        + "and there is no infinite sequence of legal steps from 1. "
                        + "Counting the initial 1 gives a sharp maximum of 28 terms.")),
                    Paragraph(Text(
                        "By the quotient rule in Section 2 and the equivalence in Lemma 3.3, each child "
                        + "is the parent times a multiplier of at least 2 that equals the child's digit sum. "
                        + "For a parent below 24 to the power d with d at most 42, a multiplier with k digits "
                        + "is bounded above by 23 times the sum of d and k. The exponential lower bound "
                        + "excludes k of 4 or more, so the multiplier is at most 23 times the sum of d and 3. "
                        + "The successor check uses the digit-sum congruence modulo 23 and evaluates digit sums "
                        + "with 45 digits of fuel, within the certified bound on each candidate product.")),
                    Paragraph(Text(
                        "At each depth the proof checks the parent widths and exhaustively compares their "
                        + "successors with the next frontier. The frontier at depth 27 has an endpoint and the "
                        + "frontier at depth 28 is empty. Any infinite sequence would supply a prefix of "
                        + "28 edges. Conjecture 7.1 for arbitrary bases remains open."))),
                DescribeRole.Theorem))));
}
