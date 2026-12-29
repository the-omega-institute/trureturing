using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Combinatorics;

internal sealed class UlamAnticodeFiveDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Certificates/Combinatorics/UlamAnticodeFive.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/sun2026ulam");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An explicit eighteen-member admissible Ulam anticode and a cardinality-preserving relabelling to the identity.",
        H("An eighteen-word anticode and the identity anchor"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ulam-five-anchor"),
                DeclarationHandle.Create(Prefix + "anchor"),
                H("The identity word"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The identity in one-line notation is [0, 1, 2, 3, 4]."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ulam-five-common-subsequence"),
                DeclarationHandle.Create(Prefix + "HasCommonSubsequence"),
                H("Ordered common subsequences"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two words share an ordered subsequence of length k if a list of length k occurs in both, in the same order."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ulam-five-no-cylinder"),
                DeclarationHandle.Create(Prefix + "NoCylinder"),
                H("Omitting every ordered triple somewhere"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For each ordered triple of distinct symbols, some family member omits it "
                    + "as a subsequence. The cylinder of a triple consists of all permutations containing it."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ulam-five-no-radius-one-ball"),
                DeclarationHandle.Create(Prefix + "NoRadiusOneBall"),
                H("Omitting a length-four subsequence at every center"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For each permutation center, some family member shares no common "
                    + "subsequence of length four with it."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ulam-five-word-admissible"),
                DeclarationHandle.Create(Prefix + "Admissible"),
                H("Admissible word families"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every member of an admissible family rearranges the identity word, "
                    + "and every pair shares an ordered subsequence of length three. The "
                    + "family must escape every triple cylinder and every radius-one Ulam "
                    + "ball. On five symbols, the Ulam distance "
                    + "is five minus the length of a longest common subsequence."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ulam-five-paper-family"),
                DeclarationHandle.Create(Prefix + "paperFamily"),
                H("The published eighteen-word construction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Take the permutations of a, b, c, x, y in which x precedes y and "
                    + "at least two of a, b, c precede x. Choose the first two symbols "
                    + "in six ordered ways from a, b, c. The remaining symbol can go "
                    + "before x, between x and y, or after y. The finite set encodes "
                    + "these eighteen words using 0, 1, 2, 3, 4 in place of a, b, c, x, y."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ulam-five-witness"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The finite witness has eighteen members"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Kernel evaluation checks that the encoded family has eighteen distinct "
                    + "members and satisfies word admissibility. The checks use all pairs of "
                    + "members, all ordered triples of distinct symbols, and all permutation centers."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ulam-five-relabel"),
                DeclarationHandle.Create(Prefix + "relabel"),
                H("Relabelling symbols in a word"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A symbol permutation acts on a word by mapping each position's symbol. The resulting map on words is injective."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ulam-five-anchored-relabel"),
                DeclarationHandle.Create(Prefix + "exists_anchored_relabel"),
                H("Relabelling an admissible family to contain the identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every admissible word family, a common bijection of the symbols "
                        + "maps it to an admissible family of the same size containing the identity. "
                        + "The radius-one condition at the identity supplies a member. Send each "
                        + "symbol of this member to its position, using that same relabelling "
                        + "throughout the family.")),
                    Paragraph(Text(
                        "The relabelling is injective on words and preserves ordered subsequences. "
                        + "Pulling each triple and each ball center back along the inverse bijection "
                        + "preserves the two exclusion conditions."))),
                DescribeRole.Theorem))));
}
