using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.UniDomination;

internal sealed class PolarityValueDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Packing value of the projective polarity graph.",
        H("Packing value of the projective polarity graph"),
        Blocks(Describe.Lean(
            DescribeId.Create("packing-value-polarity-graph"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/UniDomination/PolarityValue.packingValue_polarityGraph"),
            H("packingValue_polarityGraph"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/GraphMetrics/goddardetal2000redundance")),
            Blocks(Paragraph(Text("Any two closed neighborhoods intersect in the polarity graph. A singleton of degree one more than the field order supplies the maximum packing weight."))),
            DescribeRole.Theorem))));
}
