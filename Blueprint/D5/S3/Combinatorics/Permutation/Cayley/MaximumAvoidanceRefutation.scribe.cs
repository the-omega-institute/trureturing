using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class MaximumAvoidanceRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation.";

    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/cerbai2026pattern");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The equal-maximum patterns 1122 and 1112 reverse both finite comparisons in Conjecture 8.8.",
        H("Cayley avoidance at equal pattern maxima"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cayley-maximum-avoidance-claim"),
                DeclarationHandle.Create(Module + "claim"),
                H("The two finite readings of Conjecture 8.8"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "A Cayley word of length n and maximum k is a surjection from positions 1 through n onto letters 1 through k. "
                    + "An occurrence is a strictly increasing selection of positions preserving and reflecting letter equality and strict order. "
                    + "Conjecture 8.8 of Cerbai, Claesson, Ernst and Golab compares avoidance for any same-length Cayley patterns p and q with maximum of p at most maximum of q. "
                    + "The first reading asserts for every host length n and every common host maximum k that the number of words avoiding p is at least the number avoiding q. "
                    + "The second asserts this inequality at every host length with all host maxima included. The proposition is the disjunction of these two readings."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cayley-maximum-avoidance-result"),
                DeclarationHandle.Create(Module + "result"),
                H("Both finite comparisons are false"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Both 1122 and 1112 have length four and maximum two. In hosts of length five, an occurrence selects all but one position. "
                    + "At maximum three, the two avoidance counts are 135 and 137. Across all maxima they are 520 and 522. "
                    + "In increasing order of host maximum from zero to five, the respective count lists are (0, 1, 24, 135, 240, 120) and (0, 1, 24, 137, 240, 120). "
                    + "Surjectivity rules out larger maxima. Selecting the maximum-three class refutes the first reading, and summing the lists refutes the second. "
                    + "The result is the negation of the disjunction. The earlier ordinary-word table and Lemma 8.2 also give these counts by choosing the used letters."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("cerbai-et-al-2026-cayley-maximum-avoidance"), ResolutionKind.Refuted)))));
}
