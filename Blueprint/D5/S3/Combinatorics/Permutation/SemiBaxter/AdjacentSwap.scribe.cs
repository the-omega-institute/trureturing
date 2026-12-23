using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.SemiBaxter;

internal sealed class SemiBaxterAdjacentSwapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Permutation/SemiBaxter/AdjacentSwap.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/beatonbritt2026poweredcatalan");
    private static readonly LibraryNoteRef Kasraoui =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/kasraoui2013newwilf");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two orders of the adjacent middle pair give equinumerous avoiders.",
        H("Adjacent swaps for the middle-pair patterns"),
        Blocks(
            Describe.Lean(DescribeId.Create("literal-2143"),
                DeclarationHandle.Create(Prefix + "ContainsV2143"),
                H("An adjacent increasing middle pair"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The positions are i, j, j+1, k in increasing order with p[j] < p[i] < p[k] < p[j+1]. The one-based words permute 1 through n."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("middle-pattern-counts"),
                DeclarationHandle.Create(Prefix + "middle_patterns_ncard"),
                H("The 2-41-3 and 2-14-3 avoidance counts"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Kasraoui),
                Blocks(
                    Paragraph(Text("Kasraoui’s Corollary 1.7(b) gives the same distribution of occurrence counts for the two patterns at each permutation size. The theorem here equates the counts with zero occurrences.")),
                    Paragraph(Text("The Lean proof uses adjacent-swap normalization. Two neighbours may be exchanged if a value before the pair and a value after it lie strictly between the pair in increasing order. The ascending and descending orientations each terminate by a bounded pair-count measure.")),
                    Paragraph(Text("Disjoint swaps commute and overlapping swaps on three entries rejoin by the outer-pair swap. Each equivalence class of eligible exchanges therefore has a unique terminal word in each orientation. The two terminal forms avoid 2-14-3 and 2-41-3 respectively, and normalization gives inverse maps between them."))),
                DescribeRole.Theorem)),
        []));
}
