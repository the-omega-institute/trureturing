using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.DoubleOccurrence;

internal sealed class ContractionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/DoubleOccurrence/Contraction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Canonical blocks contract the positional mate involution.",
        H("Contracting Paired Intervals"),
        Blocks(
            Describe.Lean(DescribeId.Create("the-contraction-layout-realizes-the-mate-map"),
                DeclarationHandle.Create(Prefix + "contractionLayout_realizes"), H("The contraction layout realizes the mate map"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The starts of the maximal joined intervals index the contracted slots. Their widths and directions recover the mate map on the original positions."))), DescribeRole.Theorem))));
}
