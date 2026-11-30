using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Ov.Core;

internal sealed class NetworkDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Networks", H("Networks"),
        Blocks(
            Paragraph(Text("A tensor that is the value of a network is a restriction of the product of the wires on the edges of the network, wherever its vertices are placed. The paper uses special cases: in Lemma lem:exponents, that ⟨q⟩_uw is a restriction of ⟨q⟩_uv ⟨q⟩_vw, and the same for trees; and Lemma lem:hubs. The statements are about functions, not graphs: a vertex v has a table T v, a function of all labels, which is *local*: it depends only on the labels of the edges at v and on the indices held by the party of v.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Ov/Core/Network.of_edges"),
                H("of_edges"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Networks without other tensors: if s is the sum over all labels of the edges of the product of local tables, then s is a restriction of the product of the wires on the edges, at their places.")))))));
}
