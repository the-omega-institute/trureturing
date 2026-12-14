using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant;

internal sealed class OctagonPendantDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OctagonPendant.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Copy criteria for an octagon with all pendant leaves attached to one vertex.",
        H("Copies of the octagon with pendant leaves"),
        Blocks(
            Describe.Lean(DescribeId.Create("shah-octagon-external-neighbors"),
                DeclarationHandle.Create(Prefix + "copy_of_external_neighbors"),
                H("Attaching leaves to an octagon"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If a vertex of an octagon in a finite graph has at least k neighbors outside " +
                    "the octagon, those neighbors supply k distinct pendant leaves at that vertex."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shah-octagon-from-seven-vertex-path"),
                DeclarationHandle.Create(Prefix + "copy_of_seven_path"),
                H("Closing a seven-vertex path"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A vertex outside a seven-vertex path closes it into an octagon when it is adjacent " +
                    "to both ends. If the vertex has at least k neighbors outside the path, they " +
                    "supply k distinct pendant leaves."))),
                DescribeRole.Theorem))));
}
