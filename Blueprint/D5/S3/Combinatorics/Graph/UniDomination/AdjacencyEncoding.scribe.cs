using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.UniDomination;

internal sealed class AdjacencyEncodingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Adjacency words and the weak graph threshold.",
        H("Adjacency words and the weak graph threshold"),
        Blocks(Describe.Lean(
            DescribeId.Create("threshold-language-encode-iff"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/UniDomination/AdjacencyEncoding.thresholdLanguage_encode_iff"),
            H("thresholdLanguage_encode_iff"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The codec writes the vertex count in unary and then the row-major adjacency matrix. For a natural numerator and a positive natural denominator, membership of an encoded adjacency matrix is equivalent to the weak real comparison on its graph."))),
            DescribeRole.Theorem))));
}
