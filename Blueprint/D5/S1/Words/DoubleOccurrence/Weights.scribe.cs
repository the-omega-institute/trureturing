using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.DoubleOccurrence;

internal sealed class WeightsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/DoubleOccurrence/Weights.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Long-block weights at each size are counted by multichoose.",
        H("Allocating Lengths"),
        Blocks(
            Describe.Lean(DescribeId.Create("multisets-count-the-length-allocations"),
                DeclarationHandle.Create(Prefix + "allocation_card"), H("Multisets count the length allocations"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For b pairs and l long pairs, each long pair contributes a nonnegative increment above length two. When n is at least b plus l, multisets of size n minus b minus l on the long pairs give the allocations. Smaller n gives zero allocations."))), DescribeRole.Theorem))));
}
