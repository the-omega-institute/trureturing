using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.RotationAvoidance;

internal sealed class ArcherDecreasingCutoffDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/RotationAvoidance/ArcherDecreasingCutoff.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single cycle that avoids 1432 in every rotation has no one-line decreasing subsequence of length five or more.",
        H("The decreasing-pattern cutoff"),
        Blocks(
            Describe.Lean(DescribeId.Create("decreasing-cutoff-five"),
                DeclarationHandle.Create(Prefix + "avoidsDecreasing_ge_five"),
                H("No decreasing subsequence of length at least five"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For any single-cycle permutation that avoids 1432 in every rotation and any k at least five, its one-line form avoids the decreasing pattern of length k.")),
                    Paragraph(Text("A decreasing subsequence would give successor edges with increasing source labels and decreasing destination labels. In a two-block word, such edges can use each block interior, the edge across the cut, and the return edge at most once. In a value shuffle, ordinary edges in such a sequence have strictly increasing ranks, obtained by adding one for a high source and one for a low destination. The return edge supplies at most one further edge."))),
                DescribeRole.Theorem)
        ), []));
}
