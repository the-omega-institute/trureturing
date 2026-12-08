using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FairDivision.Necklace;

internal sealed class SignedChainLabelsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Words/alonetal2026fairnecklaces");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For an admissible list of length at least two, the number of deletions giving a positively alternating list is odd exactly when the list is alternating.",
        H("Deletion parity for signed label lists"),
        Blocks(
            Paragraph(Text("A list of length at least two with strictly increasing magnitudes and alternating signs has exactly one successful endpoint deletion. For a nonalternating admissible list, an adjacent defect survives every deletion outside its two positions. Either both positions repair it or neither does.")),
            Describe.Lean(
                DescribeId.Create("signed-chain-labels-label"),
                DeclarationHandle.Create(Module + ".Label"),
                H("Label"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A positive natural magnitude with a Boolean sign."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-chain-labels-admissible"),
                DeclarationHandle.Create(Module + ".Admissible"),
                H("Admissible"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Magnitudes are nondecreasing and equal magnitudes have equal signs."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-chain-labels-alternating"),
                DeclarationHandle.Create(Module + ".Alternating"),
                H("Alternating"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Magnitudes are strictly increasing and adjacent signs alternate."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-chain-labels-positively-alternating"),
                DeclarationHandle.Create(Module + ".PositivelyAlternating"),
                H("Positively alternating"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The list is alternating and its first sign is positive."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-chain-labels-successful-deletions"),
                DeclarationHandle.Create(Module + ".successfulDeletions"),
                H("Successful deletions"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The zero-based positions whose deletion leaves a positively alternating list."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-chain-labels-mem-successful-deletions"),
                DeclarationHandle.Create(Module + ".mem_successful_deletions"),
                H("Mem successful deletions"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A successful position is in bounds and deleting it gives a positively alternating list."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-chain-labels-successful-deletion-count"),
                DeclarationHandle.Create(Module + ".successfulDeletionCount"),
                H("Successful deletion count"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The number of successful deletions counted by position."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-chain-labels-successful-deletions-eq-empty-or-pair"),
                DeclarationHandle.Create(Module + ".successful_deletions_eq_empty_or_pair"),
                H("Successful deletions eq empty or pair"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For an admissible nonalternating list, the successful deletion set is empty or consists of two consecutive indices."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-chain-labels-successful-deletion-count-eq-one"),
                DeclarationHandle.Create(Module + ".successful_deletion_count_eq_one"),
                H("Successful deletion count eq one"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An alternating list of length at least two has exactly one successful deletion."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-chain-labels-successful-deletion-count-odd-iff"),
                DeclarationHandle.Create(Module + ".successful_deletion_count_odd_iff"),
                H("Successful deletion count odd iff"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For an admissible list of length at least two, the successful deletion count is odd exactly when the list is alternating."))),
                DescribeRole.Theorem))));
}
