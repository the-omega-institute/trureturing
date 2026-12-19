using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.ExpandedChain;

internal sealed class SuppressedCoreDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two orientations of each core edge are the two strands in one reversal pair. Each pair has its own edge index, including parallel edges and loops.",
        H("Edges of the suppressed core"),
        Blocks(
            Describe.Lean(DescribeId.Create("orient"),
                DeclarationHandle.Create(Prefix + "orient"), H("Edge and orientation indices"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose the lower-ranked start dart in each pair using a finite enumeration. Orientation zero uses that dart and orientation one uses its reverse strand."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("edge-label"),
                DeclarationHandle.Create(Prefix + "edgeLabel"), H("Expanded-chain dart labels"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Index an original dart by its oriented core edge and a position strictly less than that core edge's length. Both orientations use the same length."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("card-outgoing"),
                DeclarationHandle.Create(Prefix + "card_outgoing"), H("Branch degrees are preserved"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The number of starts with a given branch tail equals the original degree of that vertex. A core loop contributes two starts."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sum-edge-length"),
                DeclarationHandle.Create(Prefix + "sum_edgeLength"), H("The sum of lengths counts the original edges"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The expanded-chain labeling counts each graph edge in both directions. The sum over one length per reversal pair is the original edge cardinality."))), DescribeRole.Theorem))));
}
