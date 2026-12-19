using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.ExpandedChain;

internal sealed class StrandsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A start dart leaves a branch. Its length is one more than the first index at which continuation reaches a branch head.",
        H("Directed strands"),
        Blocks(
            Describe.Lean(DescribeId.Create("reverse-segment"),
                DeclarationHandle.Create(Prefix + "reverse_segment"), H("Reversing a finite segment"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A prefix ending at index n at or before the first branch head can be traversed from the reversed final dart. At index k up through n, the new dart is the reverse of the original dart at index n minus k."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reverse-involutive"),
                DeclarationHandle.Create(Prefix + "reverse_involutive"), H("Strand reversal is involutive"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Reversing a strand starts at the reversal of its terminal dart. Applying this operation twice gives the original start."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reverse-ne"),
                DeclarationHandle.Create(Prefix + "reverse_ne"), H("The two strand orientations are distinct"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A fixed strand would have a central self-reverse dart or a central step reversing its preceding dart."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("label"),
                DeclarationHandle.Create(Prefix + "label"), H("Strand positions biject with the graph darts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The position in a strand is recovered by iterating the reversed dart back to its first branch. The terminal rule gives the unique original start and position for each dart."))), DescribeRole.Definition))));
}
