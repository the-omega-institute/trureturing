using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.SemiBaxter;

internal sealed class SemiBaxterBlockDistributionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Permutation/SemiBaxter/BlockDistribution.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/beatonbritt2026poweredcatalan");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Suffix cuts give the joint semi-Baxter label distribution at each positive size.",
        H("Ordered block distributions"),
        Blocks(
            Describe.Lean(DescribeId.Create("suffix-distribution"),
                DeclarationHandle.Create(Prefix + "suffix_distribution"),
                H("The suffix distribution identity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("On an ordered list of positive block sizes, B deletes the first block and L decreases its size by one when the result stays positive. The cost of a suffix cut is the number of deleted blocks plus the amount subtracted from the first retained block.")),
                    Paragraph(Text("The exact-cost operators K obey a second-order recurrence in L+B and BL. These two operators commute on the span of the levels and their iterated first-part decreases. This yields the suffix identity from commutation of the exact-cost and tail-sum operators. At every composition the cut sums have finite support."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("label-distribution"),
                DeclarationHandle.Create(Prefix + "all_levels_labels"),
                H("Joint label counts at every positive size"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("A first block of size k followed by blocks of total size h-1 has label (h,k). The suffix identity gives the multiplicity of each child label across a whole level. The initial positive level has the single label (1,1)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("level-mass"),
                DeclarationHandle.Create(Prefix + "all_levels_count"),
                H("Total mass at every size"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Summing the joint label counts gives the WeakAscent treeCount at root label (1,1) with depth n-1 for positive size n. The empty composition contributes one at size zero."))),
                DescribeRole.Theorem)),
        []));
}
